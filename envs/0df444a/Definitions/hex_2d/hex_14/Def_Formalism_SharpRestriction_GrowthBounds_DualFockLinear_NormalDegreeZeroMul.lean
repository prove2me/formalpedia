-- Prove2me | Definitions.hex_2d.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormalDegreeZeroMul
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormalDegreeZeroMul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T22:17:37.634381+00:00
-- url     : https://prove2.me/theorems/2d140a11-79fa-58b9-8e72-1478ae5972f5
-- title:
--   Normal Degree Zero Mul
-- statement:
--   Definitions and structural lemmas for Normal Degree Zero Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/NormalDegreeZeroMul.lean

import Definitions.hex_26.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormDegUniv
import Definitions.hex_0f.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstSPtrue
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
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.L2.G.Model (Lin)
section Zero
variable {R : Type} [CommRing R] {n' k : ℕ}
end Zero
section Sub
variable (p n' : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p n') O] (w : O) (r : ℕ) {k : ℕ}
  (g : Matrix (Fin k) (Fin k) (WF p n'))
def Nsub (s : Fin n') : Matrix (Fin k) (Fin k) (KK O) := fun a b =>
  if Even s.val then (if r ≤ b.val then algebraMap O (KK O) w else 1) * (sigMat p n' O g (s.val : ℤ))⁻¹ b a
  else (if b.val < r then algebraMap O (KK O) w else 1) * sigMat p n' O g (s.val : ℤ) a b
def NsubInv (s : Fin n') : Matrix (Fin k) (Fin k) (KK O) := fun b c =>
  if Even s.val then (if r ≤ b.val then (algebraMap O (KK O) w)⁻¹ else 1) * sigMat p n' O g (s.val : ℤ) c b
  else (if b.val < r then (algebraMap O (KK O) w)⁻¹ else 1) * (sigMat p n' O g (s.val : ℤ))⁻¹ b c
variable {g}
end Sub
end Formalism.MainNotions.TestSideCounting


