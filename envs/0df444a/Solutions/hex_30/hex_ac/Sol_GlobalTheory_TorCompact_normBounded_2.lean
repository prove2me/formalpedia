-- Prove2me | solution 2 for GlobalTheory.TorCompact.normBounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:16:16.612079+00:00
-- url     : https://prove2.me/submissions/8d293aaa-058b-4396-840f-801ac89082cf

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_c4.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormOneSmallMultiplesByCocompactSubgroup
import Definitions.hex_a0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAlgebraAdelicLatticeProof
import Definitions.hex_3d.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FieldAdelicUnitTranslateBoundedOfSmallMultiples
import Definitions.hex_b7.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormOneBoundedOfUnitBoundedOfAdelicLattice
import Definitions.hex_6d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusCompactQuotientFiniteVolume
import Theorems.hex_2a.hex_11.Thm_P2M_GlobalTheory_TorCompact_star__star__463a1f1cebfa
import Theorems.hex_28.hex_08.Thm_GlobalTheory_RegSSLattice_tensorLattice
import Theorems.hex_6b.hex_d1.Thm_GlobalTheory_RegSS_fieldUnitBounded_of_packing
import Theorems.hex_40.hex_5b.Thm_GlobalTheory_RegSS_normOfUnitBounded_of_tensorLattice
import Theorems.hex_b3.hex_49.Thm_GlobalTheory_RegSS_normOnePacking
import Theorems.hex_39.hex_94.Thm_P2M_Formalism_DivisionValues_ReductionFirst_InS_star__e6df83696a45


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TorCompact
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r : ℕ}
namespace GlobalTheory.TorCompact
theorem _root_.solution (h : IsCMExt F E σ) (P : PPol σ r) : GlobalTheory.RegSS.NormBounded F (Fld P) (star' P) :=
  GlobalTheory.RegSS.normOfUnitBounded_of_tensorLattice GlobalTheory.RegSSLattice.tensorLattice F (Fld P) (star' P)
    (GlobalTheory.RegSS.fieldUnitBounded_of_packing GlobalTheory.RegSS.normOnePacking GlobalTheory.RegSSLattice.tensorLattice
      F (Fld P) (star' P) (Field.toIsField _) (star'_star' h P))
end GlobalTheory.TorCompact
