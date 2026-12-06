-- Prove2me | solution 2 for GlobalTheory.UnramIdem.exists_prod_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:51:11.80787+00:00
-- url     : https://prove2.me/submissions/04baf456-2ca6-42b2-80e5-cecea1745a88

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_15.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumRootsOfUnity
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_6e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIntegersTensorEqLetterwiseProductAinf
import Theorems.hex_8d.hex_7b.Thm_GlobalTheory_UnramIdem_aeval_surjective
import Theorems.hex_a2.hex_bb.Thm_GlobalTheory_UnramIdem_hom_ext
import Theorems.hex_41.hex_c2.Thm_GlobalTheory_UnramIdem_exists_order
import Theorems.hex_c8.hex_eb.Thm_GlobalTheory_UnramIdem_exists_hom_level
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL Polynomial
open scoped Formalism.Per
open GlobalTheory GlobalTheory.UnramIdem
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.UnramIdem
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (s : ℕ) (LL : FinExt l), Good K s LL → ∀ emb : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1), Function.Bijective emb → ∃ u : (ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL)) →ₐ[↥(OL LL)] RA LL, (∀ (c : ↥(K0 K)) (m : ℕ), 0 < m → ¬ l ∣ m → (c : Om l) ^ m = 1 → ∀ xb : OCb l, IsTiltOf (c : Om l) m xb → ∀ o : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL), (∀ i, ((o i : ↥(OL LL)) : ↥LL.1) = emb i c) → u o = (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] WittVector.teichmuller l xb) ∧ ∀ (S : Type) [CommRing S] [Algebra ↥(OL LL) S] (f f' : (ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL)) →ₐ[↥(OL LL)] S), (∀ (c : ↥(K0 K)) (m : ℕ), 0 < m → ¬ l ∣ m → (c : Om l) ^ m = 1 → ∀ o : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥(OL LL), (∀ i, ((o i : ↥(OL LL)) : ↥LL.1) = emb i c) → f o = f' o) → f = f' := by
  intro l _ P K s LL _ emb hemb
  have : FiniteDimensional ℚ_[l] ↥(K0 K) := (P.PD K).finK₀
  have : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := ⟨Module.finrank_pos.ne'⟩
  have hcard : Module.finrank ℚ_[l] ↥(K0 K) ≤ Fintype.card (ZMod (Module.finrank ℚ_[l] ↥(K0 K))) :=
    (ZMod.card _).ge
  obtain ⟨M, hM, hlM, hsep⟩ := exists_order emb hemb.1
  have gen := exists_hom_level emb hcard hsep
  obtain ⟨c₀, x₀, o₀, u₀, hc₀, hx₀, ho₀, hun, hu₀⟩ := gen M hM hlM dvd_rfl
  refine ⟨u₀, fun c m hm hl hc xb hxb o ho => ?_, fun S _ _ f f' h => ?_⟩
  · obtain ⟨-, -, -, u, -, -, -, -, hu⟩ := gen (M * m) (Nat.mul_pos hM hm)
      (fun h => ((Fact.out : l.Prime).dvd_mul.1 h).elim hlM hl) (dvd_mul_right _ _)
    have e1 := hu₀ c₀ M dvd_rfl hc₀ x₀ hx₀ o₀ ho₀
    have e2 := hu c₀ M (dvd_mul_right _ _) hc₀ x₀ hx₀ o₀ ho₀
    have e3 : u₀ o = u o := by
      obtain ⟨p, rfl⟩ := aeval_surjective hun o
      have e4 := e1.trans e2.symm
      exact (aeval_algHom_apply u₀ o₀ p).symm.trans
        ((congrArg (fun t : RA LL => aeval t p) e4).trans (aeval_algHom_apply u o₀ p))
    have hc' : c ^ m = 1 := by exact_mod_cast hc
    exact e3.trans (hu c m (dvd_mul_left _ _) hc' xb hxb o ho)
  · exact hom_ext hun f f' (h c₀ M hM hlM (congrArg Subtype.val hc₀) o₀ ho₀)
end GlobalTheory.UnramIdem
