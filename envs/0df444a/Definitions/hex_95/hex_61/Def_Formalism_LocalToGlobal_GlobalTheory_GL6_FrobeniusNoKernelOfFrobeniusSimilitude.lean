-- Prove2me | Definitions.hex_95.hex_61.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T07:41:18.336816+00:00
-- url     : https://prove2.me/theorems/95610987-035a-4c45-9bd0-1e4fb8944dac
-- title:
--   Frobenius No Kernel Of Frobenius Similitude
-- statement:
--   Definitions and structural lemmas for Frobenius No Kernel Of Frobenius Similitude, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/FrobeniusNoKernelOfFrobeniusSimilitude.lean

import Definitions.hex_40.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdelicFunctionRightTranslateDiamond
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_eb.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusIdentitiesNoKernelOfClauses
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_48.hex_37.Thm_Formalism_L2_Forms_isUnit_det_atInf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.DIV
open Formalism.GradedWeylDivisibility (blockAct)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {ι : Type} [Fintype ι]
def frameTranslate (emb : ι → E →+* ℂ) (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x))
    (γ : GL (Fin n) E) (hγ : γ ∈ UJ (σ : E →+* E) J) (y : Frames (gramC J emb)) : Frames (gramC J emb) :=
  ⟨fun τ => atInf emb (γ : Matrix (Fin n) (Fin n) E) τ * y.1 τ, fun τ => by
    rw [det_mul]; exact (isUnit_det_atInf emb γ τ).mul (y.2 τ)⟩
end Gen
variable {D : D7} {u : D.what₂.Word}
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
end


