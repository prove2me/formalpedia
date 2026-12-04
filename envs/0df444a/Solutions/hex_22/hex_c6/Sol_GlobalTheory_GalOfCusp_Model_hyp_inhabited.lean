-- Prove2me | solution 1 for GlobalTheory.GalOfCusp.Model.hyp_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:19.281228+00:00
-- url     : https://prove2.me/submissions/a482ba34-6a90-4136-8628-5b873b8f3d9a

import Mathlib
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_40.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsPolarizedOne_b0da6ee50de5d1d5
import Theorems.hex_39.hex_fc.Thm_GlobalTheory_GalOfCusp_isPolarized_triv
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_06.hex_21.Thm_GlobalTheory_nonempty_padicAlgCl_ringEquiv_complex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.GalOfCusp.Model
namespace GlobalTheory.GalOfCusp.Model
theorem _root_.solution (l : ℕ) [Fact l.Prime] : Nonempty (Qbar l ≃+* ℂ) ∧
    ∃ (π : CuspSub Qi 1) (χ : HChar (maximalRealSubfield Qi)), (CG.mk π).IsRegAlg ∧ IsPolarized π χ :=
  ⟨GlobalTheory.nonempty_padicAlgCl_ringEquiv_complex l, _, _, isPolarized_triv.2, isPolarized_triv.1⟩
end GlobalTheory.GalOfCusp.Model
