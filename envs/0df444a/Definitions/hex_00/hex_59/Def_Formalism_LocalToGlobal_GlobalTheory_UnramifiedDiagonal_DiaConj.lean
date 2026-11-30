-- Prove2me | Definitions.hex_00.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaConj
-- name    : Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaConj
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T18:59:19.258247+00:00
-- url     : https://prove2.me/theorems/0059caa4-be0d-5408-a30a-2b9f658e8884
-- title:
--   Dia Conj
-- statement:
--   Definitions and structural lemmas for Dia Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedDiagonal/DiaConj.lean

import Definitions.hex_ad.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_AdelicFunctionRightTranslateDiamond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
def conjPt (S : StepLevel F E σ J T f bad) (δ : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (κ : S.U) :
    UPts σ J (FiniteAdeleRing (𝓞 F) F) :=
  ⟨κ.1⁻¹ * δ.1 * κ.1, (UPts σ J _).mul_mem ((UPts σ J _).mul_mem ((UPts σ J _).inv_mem ((S.U_eq κ.1).1 κ.2).1) δ.2)
    ((S.U_eq κ.1).1 κ.2).1⟩
end Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal
end


