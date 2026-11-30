-- Prove2me | solution 1 for GlobalTheory.Doubling.aH_projP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:53:41.164017+00:00
-- url     : https://prove2.me/submissions/597398da-a22d-4c45-941f-40a718386db3

import Mathlib
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_5c.hex_62.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAHEqOfMemRatPts
import Theorems.hex_ee.hex_41.Thm_GlobalTheory_Doubling_aH_mapH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {m n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {Q : Matrix (Fin (n + n)) (Fin (n + n)) E}
variable (h : Q = dblGram finSumFinEquiv J)
omit [NumberField E]
namespace GlobalTheory.Doubling
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) (p : siegelH (AF F) σ Q) :
    aH _ σ Q (projP v p) = unitFin F E v (aH _ σ Q p) := by
  exact aH_mapH (evFin F v) p
end GlobalTheory.Doubling
