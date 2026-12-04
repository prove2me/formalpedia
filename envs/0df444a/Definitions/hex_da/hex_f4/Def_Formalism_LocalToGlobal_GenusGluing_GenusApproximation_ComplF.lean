-- Prove2me | Definitions.hex_da.hex_f4.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_ComplF
-- name    : Formalism_LocalToGlobal_GenusGluing_GenusApproximation_ComplF
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:46:10.128718+00:00
-- url     : https://prove2.me/theorems/daf43ab7-3c0e-556f-bf08-beecda55527c
-- title:
--   Compl F
-- statement:
--   Definitions and structural lemmas for Compl F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/ComplF.lean

import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F] (E : Type) [Field E] [NumberField E] [Algebra F E]
def eP (P : HeightOneSpectrum (𝓞 F) → Prop) : E ⊗[F] Formalism.L2.Herm.Af F :=
  (1 : E) ⊗ₜ[F] ((Formalism.L2.DIV.idemAd P : Formalism.UG.intAd F) : Formalism.L2.Herm.Af F)
def eAt (v : HeightOneSpectrum (𝓞 F)) : E ⊗[F] Formalism.L2.Herm.Af F := eP E (fun w => w = v)
def complF (v : HeightOneSpectrum (𝓞 F)) : Submonoid (𝓞 E) :=
  v.asIdeal.primeCompl.map (algebraMap (𝓞 F) (𝓞 E))
variable {E}
def locF {W : Type} [AddCommGroup W] [Module (𝓞 E) W] (v : HeightOneSpectrum (𝓞 F)) (L : Submodule (𝓞 E) W) :
    Submodule (𝓞 E) W :=
  Formalism.HermitianLatticesTheory.locS (complF E v) L
def IntAt {n : ℕ} (v : HeightOneSpectrum (𝓞 F)) (y : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) : Prop :=
  ∀ i j, eAt E v * y i j ∈ Formalism.L2.Herm.intAf F E
end Formalism.L2.GenusGluing.Gen


