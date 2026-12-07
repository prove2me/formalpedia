-- Prove2me | solution 2 for UpperTheory.Gal.NearKilling.word_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:36:19.019426+00:00
-- url     : https://prove2.me/submissions/60e2530c-bc1a-41ef-9820-93105002952f

import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_28.hex_32.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CharpolyFromTrace_LimitEig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N Polynomial
open GlobalTheory.WeilDeligne GlobalTheory.Cong
open UpperTheory UpperTheory.Gal UpperTheory.Gal.NearKilling
variable {k Γ I : Type} [Field k] [Group Γ] {a c : ℕ}
theorem solution (ρ : Γ →* GL (Fin a) k) (p : Γ × k) (L : List (Γ × k)) :
    word ρ (p :: L) = (mat ρ p.1 - p.2 • 1) * word ρ L := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
