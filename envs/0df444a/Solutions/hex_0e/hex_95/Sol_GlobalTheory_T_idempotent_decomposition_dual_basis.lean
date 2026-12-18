-- Prove2me | solution 1 for GlobalTheory.T.idempotent_decomposition_dual_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T23:00:29.112482+00:00
-- url     : https://prove2.me/submissions/ab568a42-fb10-415f-9a69-6c9bea56aa2d

import Mathlib
import Definitions.hex_a9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentDecompositionDualBasis
import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_e8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentDecompositionDualBasisStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_18.hex_46.Thm_GlobalTheory_ChainParts_eA_idem
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ] {R : Type} [CommRing R] [Algebra R Γ(B.X, ⊤)] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (b : Module.Basis (Fin n) ℤ Λ) (ev : ι → (Λ →+* R)) (cf : ι → Fin n → R) (hev : ∀ τ σ, ∑ k, cf τ k * ev σ (b k) = if σ = τ then 1 else 0) (hn : Fintype.card ι = n) (τ : ι) (M : AM B Λ) (hM : IsAdd M), eA M (fun k => algebraMap R Γ(B.X, ⊤) (cf τ k)) b ≫ eA M (fun k => algebraMap R Γ(B.X, ⊤) (cf τ k)) b =
      eA M (fun k => algebraMap R Γ(B.X, ⊤) (cf τ k)) b := by
  first | exact @GlobalTheory.ChainParts.eA_idem | exact GlobalTheory.ChainParts.eA_idem | (intros; apply GlobalTheory.ChainParts.eA_idem <;> assumption)
end _root_.GlobalTheory.T
