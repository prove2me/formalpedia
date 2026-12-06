-- Prove2me | Definitions.hex_08.hex_bc.Def_Tile_MRW20_Special
-- name    : Tile_MRW20_Special
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T20:05:37.272298+00:00
-- url     : https://prove2.me/theorems/08bc2854-3113-43f0-ba68-196758403185
-- title:
--   Tile.MRW20.Special
-- statement:
--   MRW20 Lemma 3.1, the special case pumps.
--
--   Definition layer of module `Tile.MRW20.Special` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Special.lean

import Definitions.hex_80.hex_c3.Def_Tile_MRW20_CaseB
import Definitions.hex_04.hex_f7.Def_Tile_MRW20_Confinement
import Definitions.hex_c5.hex_76.Def_Tile_MRW20_Workspace
import Definitions.hex_80.hex_0d.Def_Tile_ATAM_Paths_PumpCertificate
import Mathlib.Tactic.Linarith

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Basic

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- The bond `P_uP_{u+1}` translated by `w` is the bond `P_kP_{k+1}`. -/
theorem SpecialState.bond {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) {l : ℕ}
    (hl : l ≤ 4) : embPt P (4 * u + l) + shiftPt P i j 1 = embPt P (4 * k + l) := by
  have hk := h.lt_len
  have huk : u + 1 < P.nodes.length := by have := hsp.um; have := hsp.m_le_k; omega
  have eA0 := congrFun hsp.shift_k 0
  have eA1 := congrFun hsp.shift_k 1
  have eB0 := congrFun hsp.shift_k1 0
  have eB1 := congrFun hsp.shift_k1 1
  simp only [Pi.sub_apply] at eA0 eA1 eB0 eB1
  have h1 : pathPos P k 0 = pathPos P u 0 + (pathPos P j 0 - pathPos P i 0) := by linarith
  have h2 : pathPos P k 1 = pathPos P u 1 + (pathPos P j 1 - pathPos P i 1) := by linarith
  have h3 : pathPos P (k + 1) 0 = pathPos P (u + 1) 0 + (pathPos P j 0 - pathPos P i 0) := by
    linarith
  have h4 : pathPos P (k + 1) 1 = pathPos P (u + 1) 1 + (pathPos P j 1 - pathPos P i 1) := by
    linarith
  rw [embPt_bond P huk hl, embPt_bond P hk hl]
  refine Prod.ext ?_ ?_ <;> simp only [segPt, shiftPt, Prod.fst_add, Prod.snd_add]
  · rw [h1, h3]; ring
  · rw [h2, h4]; ring

theorem SpecialState.f0 {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) :
    f 0 = embPt P (4 * m) := by
  have := hsp.m_le_k
  have := h.lt_len
  rw [hsp.shape.endpoint, embPt_tile P (by omega)]

theorem SpecialState.sep1 {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) {z : ℤ}
    (hz : z ≤ 0) : ¬h.cut.OnCut (f z + shiftPt P i j 1) := by
  have := (hsp.sep 1 le_rfl).2 z hz
  rwa [Nat.cast_one] at this

/-- B5 vacuous (F2 §3): `u < m`. -/
theorem SpecialState.u_lt_m {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) : u < m := by
  rcases eq_or_lt_of_le hsp.um with heq | hlt
  · exfalso
    have hk := h.lt_len
    have hmk := hsp.m_le_k
    have hlo := hsp.lo
    have hb := hsp.bond (l := 0) (by norm_num)
    simp only [Nat.add_zero] at hb
    apply hsp.sep1 le_rfl
    rw [hsp.f0, ← heq, hb]
    exact h.onCut_embPt (by omega) (by omega)
  · exact hlt

/-- `l^k(0) − w = embPt (4u + 2)` is the base of the translated ray `l^k + P_jP_i`. -/
theorem SpecialState.base_eq {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) :
    embPt P (4 * u + 2) = shieldRayPt P i j k 0 := by
  have hk := h.lt_len
  have e := hsp.bond (l := 2) (by norm_num)
  rw [embPt_glueMid P hk] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [shiftPt, Prod.fst_add, Prod.snd_add] at e1 e2
  refine Prod.ext ?_ ?_ <;> simp only [shieldRayPt, shieldBase, Prod.fst_add, Prod.snd_add] <;>
    push_cast <;> linarith

end Basic

section Rho

variable {law : Model.InteractionLaw (GluePort Label)}

/-- **Row 36c data.** The core of `ρ`: `f` from the cutoff to `f 0 = P_m`, then `E[P]` backwards
from `4m` to `4u + 2`. -/
def rhoFn (P : TypedPath 2 law) (m : ℕ) (a : ℤ) (f : ℤ → Point) (n : ℕ) : Point :=
  if n ≤ (-a).toNat then f (a + n) else embPt P (4 * m - (n - (-a).toNat))

/-- **Row 36c data.** The core length of `ρ`. -/
def rhoLen (u m : ℕ) (a : ℤ) : ℕ := (-a).toNat + (4 * m - (4 * u + 2))

end Rho

section RhoState

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m s : ℕ}
  {a : ℤ} {f : ℤ → Point}

theorem SpecialState.toNat_cutoff {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) :
    (((-a).toNat : ℕ) : ℤ) = -a :=
  Int.toNat_of_nonneg (by have := hsp.shape.cutoff_nonpos; omega)

theorem rhoFn_R1 {n : ℕ} (hn : n ≤ (-a).toNat) : rhoFn P m a f n = f (a + n) := by
  unfold rhoFn; rw [if_pos hn]

theorem SpecialState.rhoFn_R2 {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f)
    {n : ℕ} (hn : (-a).toNat ≤ n) : rhoFn P m a f n = embPt P (4 * m - (n - (-a).toNat)) := by
  unfold rhoFn
  by_cases hA : n ≤ (-a).toNat
  · rw [if_pos hA]
    have ha := hsp.toNat_cutoff
    rw [show a + (n : ℤ) = 0 by omega, hsp.f0, show n - (-a).toNat = 0 by omega, Nat.sub_zero]
  · rw [if_neg hA]

theorem SpecialState.rho_step {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) :
    ∀ n < rhoLen u m a, UnitStep (rhoFn P m a f n) (rhoFn P m a f (n + 1)) := by
  intro n hn
  unfold rhoLen at hn
  have hk := h.lt_len
  have hmk := hsp.m_le_k
  have ha := hsp.toNat_cutoff
  rcases lt_or_ge n (-a).toNat with h1 | h1
  · rw [rhoFn_R1 h1.le, rhoFn_R1 h1]
    have := hsp.shape.step (a + n) (by omega)
    rwa [show a + ((n + 1 : ℕ) : ℤ) = a + n + 1 by push_cast; ring]
  · rw [hsp.rhoFn_R2 h1, hsp.rhoFn_R2 (by omega),
      show 4 * m - (n - (-a).toNat) = 4 * m - (n + 1 - (-a).toNat) + 1 by omega]
    exact (embPt_step P (by omega)).symm

theorem SpecialState.rho_inj {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) :
    ∀ s' t', s' ≤ rhoLen u m a → t' ≤ rhoLen u m a →
      rhoFn P m a f s' = rhoFn P m a f t' → s' = t' := by
  have hk := h.lt_len
  have hlo := hsp.lo
  have hmk := hsp.m_le_k
  have hum := hsp.u_lt_m
  have ha := hsp.toNat_cutoff
  have key : ∀ s' t', s' < t' → t' ≤ rhoLen u m a → rhoFn P m a f s' ≠ rhoFn P m a f t' := by
    intro s' t' hst' ht' e
    unfold rhoLen at ht'
    rcases le_or_gt s' (-a).toNat with hs1 | hs1
    · rw [rhoFn_R1 hs1] at e
      rcases le_or_gt t' (-a).toNat with ht1 | ht1
      · rw [rhoFn_R1 ht1] at e
        have := hsp.shape.simple _ _ (by omega) (by omega) e
        omega
      · rw [hsp.rhoFn_R2 ht1.le] at e
        have hon : h.cut.OnCut (f (a + s')) := by
          rw [e]; exact h.onCut_embPt (by omega) (by omega)
        have hz := (hsp.inC _ (by omega)).2.mp hon
        rw [hz, hsp.f0] at e
        have := embPt_inj P (by omega) (by omega) e
        omega
    · rw [hsp.rhoFn_R2 hs1.le, hsp.rhoFn_R2 (by omega)] at e
      have := embPt_inj P (by omega) (by omega) e
      omega
  intro s' t' hs ht e
  rcases lt_trichotomy s' t' with hlt | heq | hgt
  · exact absurd e (key _ _ hlt ht)
  · exact heq
  · exact absurd e.symm (key _ _ hgt hs)

theorem SpecialState.rho_end {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) :
    rhoFn P m a f (rhoLen u m a) = shieldRayPt P i j k 0 := by
  have hum := hsp.u_lt_m
  rw [hsp.rhoFn_R2 (by unfold rhoLen; omega), ← hsp.base_eq]
  congr 1
  unfold rhoLen
  omega

theorem SpecialState.rho_start_clear {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) :
    ∀ n ≤ rhoLen u m a, (rhoFn P m a f n).1 = (rhoFn P m a f 0).1 →
      (rhoFn P m a f 0).2 ≤ (rhoFn P m a f n).2 := by
  intro n hn hx
  unfold rhoLen at hn
  have hk := h.lt_len
  have hlo := hsp.lo
  have hmk := hsp.m_le_k
  have hum := hsp.u_lt_m
  have ha := hsp.toNat_cutoff
  have hcut := hsp.shape.cutoff_nonpos
  by_contra hy
  push_neg at hy
  have h0 : rhoFn P m a f 0 = f a := by rw [rhoFn_R1 (Nat.zero_le _)]; simp
  set r : ℕ := ((rhoFn P m a f 0).2 - (rhoFn P m a f n).2).toNat with hr
  have hr1 : 1 ≤ r := by omega
  have hpt : rhoFn P m a f n = f (a - r) := by
    rw [hsp.shape.tail_pt r]
    refine Prod.ext ?_ ?_
    · rw [hx, h0]
    · rw [h0] at hr hy
      simp only at hr hy ⊢
      omega
  rcases le_or_gt n (-a).toNat with h1 | h1
  · rw [rhoFn_R1 h1] at hpt
    have := hsp.shape.simple _ _ (by omega) (by omega) hpt
    omega
  · rw [hsp.rhoFn_R2 h1.le] at hpt
    have hon : h.cut.OnCut (f (a - r)) := by
      rw [← hpt]; exact h.onCut_embPt (by omega) (by omega)
    have := (hsp.inC _ (by omega)).2.mp hon
    omega

theorem SpecialState.rho_end_clear {h : IsShield S P i j k} (hsp : SpecialState h m₀ u m s a f) :
    ∀ n ≤ rhoLen u m a, (rhoFn P m a f n).1 = (rhoFn P m a f (rhoLen u m a)).1 →
      (rhoFn P m a f n).2 ≤ (rhoFn P m a f (rhoLen u m a)).2 := by
  intro n hn hx
  have hk := h.lt_len
  have hlo := hsp.lo
  have hmk := hsp.m_le_k
  have hum := hsp.u_lt_m
  have ha := hsp.toNat_cutoff
  rw [hsp.rho_end] at hx ⊢
  by_contra hy
  push_neg at hy
  set r : ℕ := ((rhoFn P m a f n).2 - (shieldRayPt P i j k 0).2).toNat with hr
  have hr1 : 1 ≤ r := by omega
  have hpt : rhoFn P m a f n = shieldRayPt P i j k r := by
    refine Prod.ext ?_ ?_
    · rw [hx]; rfl
    · simp only [shieldRayPt] at hr hy ⊢
      push_cast at hr hy ⊢
      omega
  have hL := (h.claim34 r).2.2 hr1
  rw [← hpt] at hL
  unfold rhoLen at hn
  rcases le_or_gt n (-a).toNat with h1 | h1
  · rw [rhoFn_R1 h1] at hL
    exact not_closedRight_of_strictLeft _ hL ((hsp.inC _ (by omega)).1)
  · rw [hsp.rhoFn_R2 h1.le] at hL
    exact hL.1 (h.onCut_embPt (by omega) (by omega))

/-- **Row 36c — the curve `ρ`** (mrw. 1948; S24) as a `TwoEndedCut`: south tail the tail of `f`,
north tail `l^k + P_jP_i`. -/
def IsShield.rhoCut (h : IsShield S P i j k) (hsp : SpecialState h m₀ u m s a f) : TwoEndedCut where
  core := microPathOfFn (rhoFn P m a f) (rhoLen u m a) hsp.rho_step hsp.rho_inj
  d0 := .negative
  d1 := .positive
  start_clear := by
    intro n hn hx
    rw [microPathOfFn_len] at hn
    rw [microPathOfFn_pt hn, microPathOfFn_pt (Nat.zero_le _)] at hx ⊢
    have := hsp.rho_start_clear n hn hx
    have hc : AxisSign.negative.coefficient = -1 := rfl
    rw [hc]; linarith
  end_clear := by
    intro n hn hx
    rw [microPathOfFn_len] at hn hx ⊢
    rw [microPathOfFn_pt hn, microPathOfFn_pt le_rfl] at hx ⊢
    have := hsp.rho_end_clear n hn hx
    have hc : AxisSign.positive.coefficient = 1 := rfl
    rw [hc]; linarith
  nondegenerate := fun _ => by decide

end RhoState

section Regions

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m s : ℕ}
  {a : ℤ} {f : ℤ → Point}

/-- The scale-four position of `P_iP_j`. -/
def wPos (P : TypedPath 2 S.glue.interactionLaw) (i j : ℕ) : Position 2 :=
  fun d => 4 * (pathPos P j d - pathPos P i d)

end Regions

section Pump

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ u m s : ℕ}
  {a : ℤ} {f : ℤ → Point}

end Pump

end MRW20

end Tile


