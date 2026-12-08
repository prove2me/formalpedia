-- Prove2me | solution 3 for Formalism.L2.G.secU_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:49:00.412967+00:00
-- url     : https://prove2.me/submissions/79f84be5-f50a-4fb3-93a7-ac319fff515d

import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_08.hex_dd.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapENe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable (F : Type) [Field F] [NumberField F] (E : Type) [Field E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n] (σE : E →ₐ[F] E) (J : Matrix n n E)
theorem solution (w : HeightOneSpectrum (𝓞 F)) (X : UPts σE J (w.adicCompletion F)) :
    (secU F E σE J w X : GL n (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) = sec F E w (X : GL n (E ⊗[F] w.adicCompletion F)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold w.adicCompletion; first | rfl | simp_all | ring | omega | grind | aesop)
