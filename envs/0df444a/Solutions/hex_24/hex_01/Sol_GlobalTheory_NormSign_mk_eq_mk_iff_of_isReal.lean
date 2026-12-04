-- Prove2me | solution 1 for GlobalTheory.NormSign.mk_eq_mk_iff_of_isReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:29:24.433877+00:00
-- url     : https://prove2.me/submissions/0d6d499a-a77b-42b5-a5a3-765932e9cd24

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_c3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenConnectedComponentOfOneInf
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_24.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsNormNearNegOneAtRealPlace
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
open Filter Topology
open GlobalTheory GlobalTheory.NormSign
open scoped Classical
namespace GlobalTheory.NormSign
theorem _root_.solution {K : Type} [Field K] [NumberField K] {j σ : K →+* ℂ}
    (hj : ComplexEmbedding.IsReal j) : InfinitePlace.mk σ = InfinitePlace.mk j ↔ σ = j := by
  rw [InfinitePlace.mk_eq_iff]
  refine ⟨fun h => h.elim id fun h => ?_, Or.inl⟩
  have e : ComplexEmbedding.conjugate j = j := ComplexEmbedding.isReal_iff.mp hj
  ext x
  have h1 := RingHom.congr_fun h x
  have h2 := RingHom.congr_fun e x
  rw [ComplexEmbedding.conjugate_coe_eq] at h1 h2
  calc σ x = starRingEnd ℂ (j x) := by rw [← h1, Complex.conj_conj]
    _ = j x := h2
end GlobalTheory.NormSign
