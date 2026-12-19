-- Prove2me | solution 1 for UpperTheory.V.Af.Gu.ParAt.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T12:49:57.173039+00:00
-- url     : https://prove2.me/submissions/b0699af0-81e6-4c10-9403-158a8de906af

import Mathlib
import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_6f.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BcDefs
import Definitions.hex_c9.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsUnitarisableTrivChar
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_36.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GuDefs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.UnitaryBC UpperTheory.V.Af
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.Gu
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime]
namespace UpperTheory.V.Af.Gu
namespace ParAt
theorem _root_.solution {n : ℕ} {ι : Qbar l ≃+* ℂ} {r : G E Ω →* GL (Fin n) (Qbar l)} {w : HeightOneSpectrum (𝓞 E)} {p p' : Par Ω w}
    (H : ParAt ι r w p) (e : ∀ A h rc, IsRec h rc → p A h rc = p' A h rc) : ParAt ι r w p' :=
  fun A h rc hrc => e A h rc hrc ▸ H A h rc hrc
end ParAt
end UpperTheory.V.Af.Gu
