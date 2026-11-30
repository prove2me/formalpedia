-- Prove2me | Definitions.hex_c4.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensityConstantOfParts
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_DensityConstantOfParts
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:28:50.998969+00:00
-- url     : https://prove2.me/theorems/c45b7e9a-6e16-546e-8b9e-fe0cb6909429
-- title:
--   Density Constant Of Parts
-- statement:
--   Definitions and structural lemmas for Density Constant Of Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/DensityConstantOfParts.lean

import Definitions.hex_4d.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensity
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBJ
def bigPt {n : ℕ} (d : Fin n → ℂ) : C.LPt := List.ofFn fun i => (1, d i)
def BigCellVan : Prop :=
  ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
    [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq)
    (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)), KB.CptCoef p.T.base F → Top.IsRadOf P p.T.base 0 F →
    ∀ d : Fin (P.r + 1) → ℂ, (∀ i, d i ≠ 0) → p.V F (bigPt d) = 0
def DensCOfParts : Prop := KB.PhiZero → KB.KloostDens → BigCellVan → KB.DensC
namespace Dens
end Dens
end Formalism.FourierDecayAlt.P.PBJ
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P


