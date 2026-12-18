-- Prove2me | solution 1 for GlobalTheory.ThetaFac.coinvLe_span_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T03:43:27.68469+00:00
-- url     : https://prove2.me/submissions/d2ec426c-e5e2-4d72-9905-2e4cd96e74e2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_03.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleFiniteWeilIdentityStatement
import Definitions.hex_1c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLatticeVectorIdentityStatement
import Definitions.hex_52.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleCasimirCompatibleStatement
import Definitions.hex_d5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLatticeSumStatement
import Definitions.hex_3e.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaComparisonStatement
import Definitions.hex_98.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleBaseCharacterCondition
import Theorems.hex_dc.hex_40.Thm_GlobalTheory_T_matched_pair_theta_lattice_sum
import Theorems.hex_86.hex_8f.Thm_GlobalTheory_T_matched_triple_casimir_compatible
import Theorems.hex_09.hex_f2.Thm_GlobalTheory_T_matched_triple_finite_weil_identity
import Theorems.hex_a8.hex_27.Thm_GlobalTheory_T_matched_triple_lattice_vector_identity
import Theorems.hex_f3.hex_81.Thm_GlobalTheory_T_modelI_eq_zero_of_hasDerivAt_line


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThetaFac
namespace GlobalTheory.ThetaFac
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W) (R : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.RealMaps F a a') (Rf : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.FinMaps F a a'), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsMatched B G X om om' R Rf → GlobalTheory.ThetaFac.CoinvLe B om' (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁) (Submodule.span ℂ {Ψ | Ψ ∈ GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁ ∧ G.M'.I om' Ψ = 0}) := by
  intro hK F E _ _ _ _ _ σ B a a' G X om om' R Rf hM
  have hFin := GlobalTheory.T.matched_triple_finite_weil_identity hK F E σ B a a' G X om om' R Rf hM
  have hCpt := GlobalTheory.T.matched_triple_lattice_vector_identity hK F E σ B a a' G X om om' R Rf hM
  have hSub := GlobalTheory.T.matched_triple_casimir_compatible hK F E σ B a a' G X om om' R Rf hM
  have hTr := GlobalTheory.T.matched_pair_theta_lattice_sum hK F E σ B a a' G X om om' R Rf hM
  have hLie := GlobalTheory.T.modelI_eq_zero_of_hasDerivAt_line hK F E σ B a a' G X om om' R Rf hM
  refine ⟨?_, ?_, ?_⟩
  · intro v g hg Φ hΦ
    refine Submodule.subset_span ⟨Submodule.sub_mem _ (hFin v g hg Φ hΦ) hΦ, ?_⟩
    rw [hSub _ (hFin v g hg Φ hΦ) _ hΦ, hTr g Φ hΦ, sub_self]
  · intro γ hγ Φ hΦ Φ₁ hΦ₁ hd
    exact Submodule.subset_span ⟨hΦ₁, hLie γ hγ Φ hΦ Φ₁ hΦ₁ hd⟩
  · intro k hk Φ hΦ
    refine Submodule.subset_span ⟨Submodule.sub_mem _ (hCpt k hk Φ hΦ) hΦ, ?_⟩
    rw [hSub _ (hCpt k hk Φ hΦ) _ hΦ, hTr k Φ hΦ, sub_self]
end GlobalTheory.ThetaFac
