-- Prove2me | Definitions.hex_fd.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeftInverseThreeBlocks
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LeftInverseThreeBlocks
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:22:42.712886+00:00
-- url     : https://prove2.me/theorems/fdb0abf2-3c38-5bb1-9d57-7c538505695d
-- title:
--   Left Inverse Three Blocks
-- statement:
--   Definitions and structural lemmas for Left Inverse Three Blocks, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LeftInverseThreeBlocks.lean

import Mathlib
import Definitions.hex_2e.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RootCoordinateFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
namespace Formalism.L2.SG.RealObj.ThreeBlockFrameInverses
section Gen
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
end Gen
section Blocks
variable {r : ℕ}
def Pl (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := diagonal fun i => if i = Fin.last r then 1 else 0
def Em (r : ℕ) : Matrix (Fin (r + 1)) (Fin r) ℂ := of fun i b => if i = Fin.castSucc b then 1 else 0
def Gm (t : ℂ) : Matrix (Fin (r + 1) ⊕ Fin r) (Fin (r + 1) ⊕ Fin r) ℂ := fromBlocks (t • Pl r) (Em r) (Em r)ᵀ 0
variable {P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
def Rm (P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : Matrix (Fin (r + 1)) (Fin r) ℂ := (P.map star)⁻¹ * Em r
def Ym (P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : Matrix (Fin r) (Fin r) ℂ := (Em r)ᵀ * Rm P
def Cm (P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : Matrix (Fin r) (Fin r) ℂ := (Rm P)ᴴ * Pl r * Rm P
def isotropicCorrectionMatrix (t : ℂ) (P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (-(2 * t)⁻¹) • (((Em r)ᵀ * P.map star * Em r)ᴴ * Cm P)
def Xm (t : ℂ) (P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : Matrix (Fin (r + 1)) (Fin r) ℂ :=
  Em r * isotropicCorrectionMatrix t P + t⁻¹ • (Pl r * Rm P)
def Mm (t : ℂ) (P : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    Matrix (Fin (r + 1) ⊕ Fin r) (Fin (r + 1) ⊕ Fin r) ℂ :=
  fromBlocks Pᵀ (Xm t P) 0 (Ym P)
end Blocks
section Main
variable {n r : ℕ}
def Sm {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : Matrix (Fin n) ι ℂ) (K : Matrix ι (Fin n) ℂ)
    (M : Matrix ι ι ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  1 + Φ * (M - 1) * K
def Phi (e f : Fin r → Fin n → ℂ) (z : Fin n → ℂ) : Matrix (Fin n) (Fin (r + 1) ⊕ Fin r) ℂ :=
  of fun k i => Sum.elim (fam e z) f i k
def Km (ε : Fin n → Bool) (e f : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (t : ℂ) :
    Matrix (Fin (r + 1) ⊕ Fin r) (Fin n) ℂ :=
  @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid
    (@HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid (Gm (r := r) t⁻¹) (Phi e f z).conjTranspose)
    (Formalism.REAL.Jm ε)
end Main
end Formalism.L2.SG.RealObj.ThreeBlockFrameInverses


