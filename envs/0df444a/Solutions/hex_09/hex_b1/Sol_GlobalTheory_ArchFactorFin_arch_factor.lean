-- Prove2me | solution 1 for GlobalTheory.ArchFactorFin.arch_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:21.646999+00:00
-- url     : https://prove2.me/submissions/fe3d43d7-17db-4618-8ca2-57e7fcdfe531

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DixmierCommutantScalar
import Definitions.hex_a0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisFin
import Definitions.hex_7d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergPreservesSchwartzBruhatStatement
import Definitions.hex_19.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankSchwartzBruhatLeAleph0Statement
import Definitions.hex_26.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterNontrivialAtFinitePlaceStatement
import Definitions.hex_3a.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFiniteAdelicIrreducibleStatement
import Definitions.hex_73.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzInfinitePlaceApprox
import Theorems.hex_6f.hex_ff.Thm_GlobalTheory_ArchFactorFin_exists_arch_factor_of_comm
import Theorems.hex_ef.hex_13.Thm_GlobalTheory_ArchFactorFin_comm_heisA
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Filter Topology
open GlobalTheory.FinHeis
open scoped Classical Matrix
open GlobalTheory GlobalTheory.ArchFactorFin
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ArchFactorFin
theorem _root_.solution : KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf → ∀ h ∈ UAt σ G.W (evI F),
    ∀ f : SInf F (Fin a' × Fin (a + a')), ∃ u : SInf F (Fin a' × Fin (a + a')),
      ∀ g ∈ SB (Fin a' × Fin (a + a') → Af F), om' (1, h) (pureA F f g) = pureA F u g := by
  intro _ F E _ _ _ _ _ σ B a a' G X om om' R Rf hM h hh f
  exact exists_arch_factor_of_comm B.ψ hM.triple.base.std (om' (1, h)) (fun Φ hΦ => hM.triple.weil'.1.1.toIsSplitting.pres h Φ hΦ)
    (fun x y Φ hΦ => comm_heisA hM hh x y hΦ) f
end GlobalTheory.ArchFactorFin
