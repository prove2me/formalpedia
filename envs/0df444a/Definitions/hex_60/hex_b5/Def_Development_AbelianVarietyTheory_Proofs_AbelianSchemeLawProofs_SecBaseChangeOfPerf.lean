-- Prove2me | Definitions.hex_60.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecBaseChangeOfPerf
-- name    : Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecBaseChangeOfPerf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:17:57.610935+00:00
-- url     : https://prove2.me/theorems/60b52d74-2139-4a72-b887-1f1cd7ba5741
-- title:
--   Sec Base Change Of Perf
-- statement:
--   Definitions and structural lemmas for Sec Base Change Of Perf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/SecBaseChangeOfPerf.lean

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_01.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_iso_linComb
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (gs gm gs_eq gs_res gs_pull gs_mul gs_unit fn_ext sec_trans ChartPull chartPullSame
  gm_pull_g gm_linComb mem_pull LBIso iso_linComb isGen_iff)
noncomputable section
namespace GlobalTheory.AbLaw.SecBC
section General
variable {X X' Y Z : Scheme.{0}}
theorem gs_rp (h : X' ⟶ X) {U : X.Opens} {V : X'.Opens} (le : V ≤ h ⁻¹ᵁ U) (r : Z ⟶ X') (z : Z) (hz : r z ∈ V)
    (a : Γ(X, U)) : gs r z V ((X'.presheaf.map (homOfLE le).op).hom ((h.app U).hom a)) = gs (r ≫ h) z U a :=
  (gs_res r z le hz _).trans (gs_pull r h z U (le hz) a)
def secChart {A' : LB X'} {A : LB X} {h : X' ⟶ X} (a : ChartPull A' A h) (s : LB.Sec A) : LB.Sec A' where
  f i := (X'.presheaf.map (homOfLE (a.le i)).op).hom ((h.app _).hom (s.f (a.idx i)))
  compat i j := fn_ext fun y hy => by
    have hm : h y ∈ A.U (a.idx i) ⊓ A.U (a.idx j) := ⟨a.le i hy.1, a.le j hy.2⟩
    have e := congrArg (gs h y (A.U (a.idx i) ⊓ A.U (a.idx j))) (s.compat (a.idx i) (a.idx j))
    rw [gs_res h y _ hm, gs_mul h y _ hm, gs_res h y _ hm, gs_unit h y _ hm, ← a.g y i j hy.1 hy.2] at e
    rw [gs_res (𝟙 X') y inf_le_left hy, gs_mul (𝟙 X') y _ hy, gs_res (𝟙 X') y inf_le_right hy, gs_unit (𝟙 X') y _ hy,
      gs_rp h _ (𝟙 X') y hy.1, gs_rp h _ (𝟙 X') y hy.2, Category.id_comp]
    exact e
variable (L : LB Y) {K : Type} [Fintype K] (φ : K → (X ⟶ Y)) (ε : K → ℤ) (π : X' ⟶ X) (ψ : K → (X' ⟶ Y))
  (e : ∀ k, ψ k = π ≫ φ k)
include e in

theorem mem_wchart_iff (j : K → L.ι) (y : X') : y ∈ LB.wchart L ψ j ↔ π y ∈ LB.wchart L φ j := by
  obtain rfl : ψ = fun k => π ≫ φ k := funext e
  exact ⟨fun hy => Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy k,
    fun hy => Set.mem_iInter.2 fun k => Set.mem_iInter.1 hy k⟩
def chartIn : ChartPull (LB.LinComb L ψ ε) ((LB.LinComb L φ ε).pull π) (𝟙 X') :=
  have le : ∀ j : K → L.ι, LB.wchart L ψ j ≤ ((LB.LinComb L φ ε).pull π).U (fun _ => j) := fun j y hy =>
    (mem_pull (L := LB.LinComb L φ ε)).2 ((mem_wchart_iff L φ π ψ e j y).1 hy)
  { idx := fun j _ => j
    le := le
    g := fun y j j' hj hj' => ((chartPullSame L _ φ ε π e).g y j j' hj hj').trans
      ((gm_pull_g (LB.LinComb L φ ε) π (𝟙 X') y _ _ (le j hj) (le j' hj')).trans
        (by rw [Category.id_comp]; rfl)).symm }
def chartOut : ChartPull ((LB.LinComb L φ ε).pull π) (LB.LinComb L ψ ε) (𝟙 X') :=
  have le : ∀ J : PUnit → K → L.ι, ((LB.LinComb L φ ε).pull π).U J ≤ LB.wchart L ψ (J PUnit.unit) :=
    fun J y hy => (mem_wchart_iff L φ π ψ e _ y).2 ((mem_pull (L := LB.LinComb L φ ε)).1 hy)
  { idx := fun J => J PUnit.unit
    le := le
    g := fun y J J' hj hj' => ((gm_pull_g (LB.LinComb L φ ε) π (𝟙 X') y J J' hj hj').trans
      (by rw [Category.id_comp]; rfl)).trans ((chartPullSame L _ φ ε π e).g y _ _ (le J hj) (le J' hj')).symm }
variable {L φ ε} {R : Type} [CommRing R] {f : X ⟶ Spec (CommRingCat.of R)} (F : Perf f (LB.LinComb L φ ε))
  {R' : Type} [CommRing R']
def Rep (c : R' →+* Γ(X', ⊤)) (v : Fin F.a → R') (s : ∀ j, Γ(X', LB.wchart L ψ j)) : Prop :=
  ∀ (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z) (i : F.I), π (r z) ∈ F.W i →
    gs r z (LB.wchart L ψ (F.ch i)) (s (F.ch i)) = ∑ k, gs r z ⊤ (c (v k)) * gs (r ≫ π) z (F.W i) (F.u k i)
variable {F π ψ}
include e in

theorem Rep.pull {X'' : Scheme.{0}} {R'' : Type} [CommRing R''] {c : R' →+* Γ(X', ⊤)} {c' : R'' →+* Γ(X'', ⊤)}
    {v : Fin F.a → R'} {v' : Fin F.a → R''} {s : ∀ j, Γ(X', LB.wchart L ψ j)} (h : Rep π ψ F c v s)
    (ρ : X'' ⟶ X') {π' : X'' ⟶ X} (hπ : π' = ρ ≫ π) {ψ' : K → (X'' ⟶ Y)} (e' : ∀ k, ψ' k = ρ ≫ ψ k)
    (hv : ∀ k, c' (v' k) = ρ.appTop.hom (c (v k))) {s' : ∀ j, Γ(X'', LB.wchart L ψ' j)}
    (le : ∀ j, LB.wchart L ψ' j ≤ ρ ⁻¹ᵁ LB.wchart L ψ j)
    (hs : ∀ j, s' j = (X''.presheaf.map (homOfLE (le j)).op).hom ((ρ.app _).hom (s j))) :
    Rep π' ψ' F c' v' s' := by
  subst hπ
  intro Z r z i hi
  have hm : r z ∈ LB.wchart L ψ' (F.ch i) :=
    (mem_wchart_iff L ψ ρ ψ' e' _ _).2 ((mem_wchart_iff L φ π ψ e _ _).2 (F.le i hi))
  refine ((congrArg (gs r z _) (hs (F.ch i))).trans ((gs_rp ρ _ r z hm _).trans (h Z (r ≫ ρ) z i hi))).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  rw [hv, Category.assoc]
  exact congrArg (· * _) (gs_pull r ρ z ⊤ trivial _).symm
end General
section Family
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] (L : LB A.left) (n : ℤ) {R : Type} [CommRing R]
  {t₀ : Spec (CommRingCat.of R) ⟶ S} {T T' : Over S}
def cfun (h : T ⟶ Over.mk t₀) : R →+* Γ(T.left, ⊤) :=
  h.left.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
omit [GrpObj A] in

theorem snd_eq (h : T' ⟶ T) : (snd T' A).left = (h ▷ A).left ≫ (snd T A).left := by
  rw [← Over.comp_left, whiskerRight_snd]
omit [GrpObj A] in

theorem fst_eq (h : T' ⟶ T) : (h ▷ A).left ≫ (fst T A).left = (fst T' A).left ≫ h.left := by
  rw [← Over.comp_left, whiskerRight_fst, Over.comp_left]
variable {A L n} (F : Perf (fst (Over.mk t₀) A).left (LPow A L n (Over.mk t₀)))
abbrev RepAt (h : T ⟶ Over.mk t₀) (v : Fin F.a → Γ(T.left, ⊤)) (s : LB.Sec (LPow A L n T)) : Prop :=
  Rep (L := L) (φ := fun _ : Fin 1 => (snd (Over.mk t₀) A).left) (ε := fun _ => n) (h ▷ A).left
    (fun _ : Fin 1 => (snd T A).left) F (fst T A).left.appTop.hom v s.f
variable {F}
theorem RepAt.pull {h : T ⟶ Over.mk t₀} {v : Fin F.a → R} {s : LB.Sec (LPow A L n T)}
    (H : RepAt F h (fun k => cfun h (v k)) s) (h' : T' ⟶ T) {s' : LB.Sec (LPow A L n T')}
    (hs : IsPullSec A L n (h' ▷ A) (whiskerRight_snd h' A) s s') :
    RepAt F (h' ≫ h) (fun k => cfun (h' ≫ h) (v k)) s' := by
  refine Rep.pull (fun _ => snd_eq A h) H (h' ▷ A).left (by rw [comp_whiskerRight, Over.comp_left])
    (fun _ => snd_eq A h') (fun k => ?_) _ hs
  have e := congrArg (fun q => q.appTop.hom (cfun h (v k))) (fst_eq A h')
  exact e.symm
end Family
section Main
def chartPw {X : Scheme.{0}} (L : LB X) (n : ℤ) :
    ChartPull ((pw L n).pull (𝟙 X)) (LB.LinComb L (fun _ : Fin 1 => 𝟙 X) (fun _ => n)) (𝟙 X) :=
  have le : ∀ J : PUnit → L.ι, ((pw L n).pull (𝟙 X)).U J ≤ LB.wchart L (fun _ : Fin 1 => 𝟙 X) (fun _ => J PUnit.unit) :=
    fun _ _ hy => Set.mem_iInter.2 fun _ => (mem_pull (L := pw L n)).1 hy
  { idx := fun J _ => J PUnit.unit
    le := le
    g := fun y J J' hj hj' => by
      refine (gm_pull_g (pw L n) (𝟙 X) (𝟙 X) y J J' hj hj').trans (Eq.trans ?_
        (gm_linComb L (fun _ : Fin 1 => 𝟙 X) (fun _ => n) (𝟙 X) y _ _ (le J hj) (le J' hj')).symm)
      rw [Fintype.prod_unique]
      exact map_zpow _ _ _ }
end Main
end GlobalTheory.AbLaw.SecBC


