-- Prove2me | Definitions.hex_f9.hex_07.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
-- name    : Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IsUnitDetBlockPreimage
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T19:40:59.877593+00:00
-- url     : https://prove2.me/theorems/f907c0ba-88b1-5acb-9494-c8577fd8dabb
-- title:
--   Is Unit Det Block Preimage
-- statement:
--   Definitions and structural lemmas for Is Unit Det Block Preimage, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/TiedFamilies/IsUnitDetBlockPreimage.lean

import Definitions.hex_ca.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_CmpHyp0P
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix MvPolynomial
open scoped TensorProduct
section Gen
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)
def genericBlockMatrix (v : Fin P.nV) (s : Fin (P.n' v)) : Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) (XR P ℂ) :=
  Matrix.of fun a b => X (⟨v, (s, (a, b))⟩ : Var P)
def genDet : XR P ℂ := ∏ v, ∏ s : Fin (P.n' v), (genericBlockMatrix P v s).det
variable {Tau : Type} [Fintype Tau] {n : ℕ}
def cRev (z : Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ) : Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ :=
  ((z.submatrix id Fin.rev)ᵀ)⁻¹
def blockPreimageMatrix (z : ∀ v, Fin (P.n' v) → Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ) (x : Σ v : Fin P.nV, Fin (P.n' v)) :
    Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ :=
  if Even x.2.val then z x.1 x.2 else cRev P (z x.1 x.2)
def frameOf (h : P.m + 1 = n) (pos : (Σ v : Fin P.nV, Fin (P.n' v)) ≃ Tau) (M : Tau → Matrix (Fin n) (Fin n) ℂ)
    (z : ∀ v, Fin (P.n' v) → Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) ℂ) : Tau → Matrix (Fin n) (Fin n) ℂ :=
  fun τ => (M τ)⁻¹ * (blockPreimageMatrix P z (pos.symm τ)).submatrix (finCongr h).symm (finCongr h).symm
end Gen
section Loc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {Tau : Type} [Fintype Tau] {p : ℕ}
end Loc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.G


