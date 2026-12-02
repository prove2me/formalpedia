-- Prove2me | Definitions.hex_c4.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LseqOfFlatTower
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:36:54.694157+00:00
-- url     : https://prove2.me/theorems/c48222e4-f2e2-54c5-9caa-f48179f76809
-- title:
--   Lseq Of Flat Tower
-- statement:
--   Definitions and structural lemmas for Lseq Of Flat Tower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LseqOfFlatTower.lean

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
import Theorems.hex_33.hex_6c.Thm_GlobalTheory_CompanionTheory_LsRho_mapH_eq_self
import Theorems.hex_d7.hex_62.Thm_GlobalTheory_CompanionTheory_LsRho_mapH_of_comp
import Theorems.hex_a0.hex_37.Thm_GlobalTheory_CompanionTheory_TowFlat_mapH_bij
import Theorems.hex_f3.hex_47.Thm_GlobalTheory_CompanionTheory_TowFlat_mem_lpow
import Theorems.hex_60.hex_11.Thm_GlobalTheory_CompanionTheory_TowFlat_ses_flat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls GlobalTheory.CompanionTheory.LsRho
namespace GlobalTheory.CompanionTheory.TowFlat
variable {W : Type} [CommRing W]
section General
variable {l : ℕ}
end General
section Tower
variable (l : ℕ) (Kt : ℕ → Cx.{1} W) (ψ : ∀ n, Cx.Hom (Kt n) (quo l (Kt (n + 1)) n) (RingHom.id W))
def tr {b m : ℕ} (hb : b ≤ m) {c : ℕ} (h : m ≤ c) : Cx.Hom (quo l (Kt m) b) (quo l (Kt c) b) (RingHom.id W) :=
  Nat.leRec (motive := fun c _ => Cx.Hom (quo l (Kt m) b) (quo l (Kt c) b) (RingHom.id W))
    (Cx.Hom.id _) (fun c hc t => t.comp (qred l (ψ c) (hb.trans hc))) h
theorem tr_self_f {b m : ℕ} (hb : b ≤ m) (i : ℕ) (x : (quo l (Kt m) b).X i) :
    (tr l Kt ψ hb (le_refl m)).f i x = x := by
  unfold tr
  rw [Nat.leRec_self]
  rfl
theorem tr_succ_f {b m : ℕ} (hb : b ≤ m) {c : ℕ} (h : m ≤ c) (h' : m ≤ c + 1) (i : ℕ) (x : (quo l (Kt m) b).X i) :
    (tr l Kt ψ hb h').f i x = (qred l (ψ c) (hb.trans h)).f i ((tr l Kt ψ hb h).f i x) := by
  unfold tr
  rw [Nat.leRec_succ]
  rfl
theorem tr_succ_H {b m : ℕ} (hb : b ≤ m) {c : ℕ} (h : m ≤ c) (h' : m ≤ c + 1) (j : ℕ) (u : (quo l (Kt m) b).H j) :
    (tr l Kt ψ hb h').mapH j u = (qred l (ψ c) (hb.trans h)).mapH j ((tr l Kt ψ hb h).mapH j u) :=
  mapH_of_comp _ _ _ j (tr_succ_f l Kt ψ hb h h' j) u
theorem tr_bij (hq : ∀ m b (h : b ≤ m) j, Function.Bijective ((qred l (ψ m) h).mapH j))
    {b m : ℕ} (hb : b ≤ m) {c : ℕ} (h : m ≤ c) (j : ℕ) : Function.Bijective ((tr l Kt ψ hb h).mapH j) := by
  induction c, h using Nat.le_induction with
  | base =>
    have e : ⇑((tr l Kt ψ hb (le_refl m)).mapH j) = id :=
      funext fun u => mapH_eq_self _ j (tr_self_f l Kt ψ hb j) u
    rw [e]
    exact Function.bijective_id
  | succ c hc ih =>
    have e : ⇑((tr l Kt ψ hb (Nat.le_succ_of_le hc)).mapH j) =
        ⇑((qred l (ψ c) (hb.trans hc)).mapH j) ∘ ⇑((tr l Kt ψ hb hc).mapH j) :=
      funext fun u => tr_succ_H l Kt ψ hb hc _ j u
    rw [e]
    exact (hq _ _ _ j).comp ih
def theta (j : ℕ) {b c : ℕ} (h : b ≤ c) : (Kt b).H j →ₗ[W] (quo l (Kt c) b).H j :=
  ((tr l Kt ψ (le_refl b) h).mapH j).comp ((prj l (Kt b) b).mapH j)
theorem prj_bij (hF : ∀ c, FlatL l c (Kt c)) (b j : ℕ) : Function.Bijective ((prj l (Kt b) b).mapH j) := by
  refine mapH_bij _ (fun i => ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, Submodule.mkQ_surjective _⟩) j
  obtain ⟨y, rfl⟩ := mem_lpow.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
  exact (hF b i).1 y
variable {l Kt ψ}
theorem theta_bij (hF : ∀ c, FlatL l c (Kt c)) (hq : ∀ m b (h : b ≤ m) j, Function.Bijective ((qred l (ψ m) h).mapH j))
    (j : ℕ) {b c : ℕ} (h : b ≤ c) : Function.Bijective (theta l Kt ψ j h) :=
  (tr_bij l Kt ψ hq (le_refl b) h j).comp (prj_bij l Kt hF b j)
def thetaE (hF : ∀ c, FlatL l c (Kt c)) (hq : ∀ m b (h : b ≤ m) j, Function.Bijective ((qred l (ψ m) h).mapH j))
    (j : ℕ) {b c : ℕ} (h : b ≤ c) : (Kt b).H j ≃ₗ[W] (quo l (Kt c) b).H j :=
  LinearEquiv.ofBijective (theta l Kt ψ j h) (theta_bij hF hq j h)
def rhoT (hF : ∀ c, FlatL l c (Kt c)) (hq : ∀ m b (h : b ≤ m) j, Function.Bijective ((qred l (ψ m) h).mapH j))
    (j c b : ℕ) : (Kt c).H j →ₗ[W] (Kt b).H j :=
  if h : b ≤ c then (thetaE hF hq j h).symm.toLinearMap ∘ₗ (prj l (Kt c) b).mapH j else 0
def nuT (hF : ∀ c, FlatL l c (Kt c)) (j a c : ℕ) : (Kt a).H j →ₗ[W] (Kt c).H j :=
  if h : a ≤ c then ((mulc l (Kt c) h (fun i => (hF c i).1)).mapH j) ∘ₗ theta l Kt ψ j h else 0
theorem le_left {a b c : ℕ} (hc : a + b = c) : a ≤ c := by omega
theorem le_right {a b c : ℕ} (hc : a + b = c) : b ≤ c := by omega
def deltaG (hF : ∀ c, FlatL l c (Kt c)) (hq : ∀ m b (h : b ≤ m) j, Function.Bijective ((qred l (ψ m) h).mapH j))
    (j a b c : ℕ) (hc : a + b = c) : (Kt b).H j →ₗ[W] (Kt a).H (j + 1) :=
  (thetaE hF hq (j + 1) (le_left hc)).symm.toLinearMap ∘ₗ
    cn (ses_flat (hF c) hc (le_left hc) (fun i => (hF c i).1)) j ∘ₗ theta l Kt ψ j (le_right hc)
variable (hψ : ∀ n j, Function.Bijective ((ψ n).mapH j))
end Tower
end GlobalTheory.CompanionTheory.TowFlat
end


