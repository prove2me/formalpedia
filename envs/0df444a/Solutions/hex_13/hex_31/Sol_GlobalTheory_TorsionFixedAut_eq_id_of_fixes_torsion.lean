-- Prove2me | solution 1 for GlobalTheory.TorsionFixedAut.eq_id_of_fixes_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:40:33.014143+00:00
-- url     : https://prove2.me/submissions/f54b4e1a-c756-458b-bc96-5a0dbd526e7d

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_b6.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_EqIdOfFixesTorsion
import Theorems.hex_f4.hex_13.Thm_GlobalTheory_TorsionFixedAut_exists_gen_pull
import Theorems.hex_e0.hex_d5.Thm_GlobalTheory_TorsionFixedAut_exists_eigenvector
import Theorems.hex_d3.hex_b2.Thm_GlobalTheory_TorsionFixedAut_exists_twist_map
import Theorems.hex_61.hex_1c.Thm_GlobalTheory_TorsionFixedAut_exists_twist_symLift
import Theorems.hex_32.hex_f1.Thm_GlobalTheory_TorsionFixedAut_twist_comm
import Theorems.hex_3c.hex_ad.Thm_GlobalTheory_TorsionFixedAut_eq_id_of_twist_smul
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr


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
noncomputable section
open GlobalTheory GlobalTheory.TorsionFixedAut
open ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
set_option maxHeartbeats 1000000
namespace GlobalTheory.TorsionFixedAut
theorem _root_.solution : GlobalFnsSt → SymLiftSt → (∀ (S : Scheme.{0}) (P : PolAV S) (k : ℤ) (T : Over S), ∃ ρ : ThetaGrp P.A P.L k T → (SecM P.A P.L k T ≃ₗ[Γ(T.left, ⊤)] SecM P.A P.L k T), (∀ θ s s', IsActOf P.A P.L k θ s s' ↔ ρ θ (SecM.ofSec P.A s) = SecM.ofSec P.A s') ∧ (∀ θx θy c, CommIsOf P.A P.L k θx θy c → ∀ v, ρ θx (ρ θy v) = (c : Γ(T.left, ⊤)) • ρ θy (ρ θx v)) ∧ (∀ θ θ', θ.pt = θ'.pt → ∃ c : Γ(T.left, ⊤)ˣ, ∀ v, ρ θ' v = (c : Γ(T.left, ⊤)) • ρ θ v) ∧ ∀ θx θy, ∃ θ, θ.pt = θx.pt * θy.pt ∧ ∀ v, ρ θ v = ρ θx (ρ θy v)) → (∀ (S : Scheme.{0}) (P : PolAV S) (k : ℕ) (T : Over S), (∀ (θx θy : ThetaGrp P.A P.L k T) (c : Γ(T.left, ⊤)ˣ), WeilIs P.A P.L k θx.pt θy.pt c ↔ CommIsOf P.A P.L k θx θy c) ∧ (∀ x : T ⟶ P.A, x ^ k = 1 → Subsingleton T.left → ∃ θ : ThetaGrp P.A P.L k T, θ.pt = x ∧ (Odd k → SymLift P.A P.L k k x θ))) → IrredSt → GlobalSectionsRankAlgClosed → AmpleSt → KerPowSt → ∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))) (n : ℕ), Odd n → 5 ≤ n → (n : K) ≠ 0 → ∀ σ : P.A ≅ P.A, IsMonHom σ.hom → (∃ c : LB.Gen (LB.LinComb P.L (K := Fin 2) ![σ.hom.left, 𝟙 P.A.left] ![1, -1]), c.IsGen) → (∀ x : baseOver (Spec (CommRingCat.of K)) ⟶ P.A, x ^ n = 1 → x ≫ σ.hom = x) → σ.hom = 𝟙 P.A := by
  intro _ hSym hρ hWC hIrr hH0 hAmp hKer K _ _ P n hodd h5 hnK σ hσ ⟨c, hc⟩ hfix
  have := P.isAb.comm
  let S := Spec (CommRingCat.of K)
  let T : Over S := baseOver S
  let e : K ≃+* Γ(T.left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv
  have hsub : Subsingleton T.left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hunit : IsUnit (n : Γ(S, ⊤)) := by
    have := (Ne.isUnit hnK).map e
    rwa [map_natCast] at this
  obtain ⟨ρ, hact, -, hsc, -⟩ := hρ S P n T
  obtain ⟨F, hF⟩ := exists_twist_map σ.hom c P.isLB hc n T
  have comm : ∀ (θ : ThetaGrp P.A P.L n T) (v), F (ρ θ v) = ρ θ (F v) := by
    intro θ v
    have hn : θ.pt ^ n = 1 := (hKer S P n (by omega) T θ.pt).1 fun p =>
      ⟨⊤, trivial, exists_gen_pull _ θ.φ θ.isGen _⟩
    obtain ⟨θ₀, h₀, hs⟩ := (hWC S P n T).2 θ.pt hn hsub
    obtain ⟨a, ha⟩ := hsc θ₀ θ h₀
    rw [ha, ha, map_smul]
    congr 1
    rw [← h₀] at hn hs
    obtain ⟨t, ht, hst, hv⟩ := exists_twist_symLift σ.hom c P.isLB hc θ₀ hn (hfix _ hn) (hs hodd)
    have hcorr := (hSym S P n hodd hunit T θ₀.pt hn).2 _ _ hst (hs hodd)
    exact twist_comm σ.hom c P.isLB F hF θ₀ (hfix _ hn) (fun y J hJ => (val_corr hJ hcorr _).symm.trans (hv _ _ y J hJ))
      ((hact _ _ _).2 rfl) ((hact _ _ _).2 rfl)
  obtain ⟨a, v₀, hv₀, hav⟩ := exists_eigenvector e (M := SecM P.A P.L n T)
    (by rw [hH0 K P n (by omega)]; exact pow_ne_zero _ (by omega)) F
  obtain ⟨V, hV⟩ : ∃ V : Submodule Γ(T.left, ⊤) (SecM P.A P.L n T), ∀ v, v ∈ V ↔ F v = a • v :=
    ⟨LinearMap.eqLocus F (a • LinearMap.id), fun v => LinearMap.mem_eqLocus⟩
  have hW := hIrr K P n (Or.inr (by omega)) hnK V fun θ s s' h hs => by
    have stable : ∀ w : SecM P.A P.L n T, w ∈ V → ρ θ w ∈ V := fun w hw =>
      (hV _).2 ((comm θ w).trans ((congrArg (ρ θ) ((hV w).1 hw)).trans (map_smul (ρ θ) a w)))
    exact (congrArg (· ∈ V) ((hact θ s s').1 h)).mp (stable _ hs)
  have hall : ∀ v, F v = a • v := by
    rcases hW with h | h
    · exact absurd ((Submodule.eq_bot_iff _).1 h v₀ ((hV _).2 hav)) hv₀
    · exact fun v => (hV v).1 (h.ge Submodule.mem_top)
  exact eq_id_of_twist_smul σ.hom c P.isLB (isAffineOpen_top S) (hAmp S P n (by omega)).2 a fun v Z r z J hJ => by
    rw [← hall]; exact hF v Z r z J hJ
end GlobalTheory.TorsionFixedAut
