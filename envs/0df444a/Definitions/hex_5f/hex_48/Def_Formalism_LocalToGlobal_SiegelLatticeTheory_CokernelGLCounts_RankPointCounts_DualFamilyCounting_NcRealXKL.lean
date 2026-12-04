-- Prove2me | Definitions.hex_5f.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKL
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:21:35.728497+00:00
-- url     : https://prove2.me/theorems/5f480828-95c4-5da9-a719-292b1f7c84ca
-- title:
--   Nc Real XKL
-- statement:
--   Definitions and structural lemmas for Nc Real XKL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXKL.lean

import Mathlib
import Definitions.hex_cc.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXKS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix NumberField Formalism.BasicNotions
open scoped ENNReal
namespace Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
  Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
def mOf : {n r k : ℕ} → n = 2 * r + k + 1 → (ε : Fin n → Bool) → (Fin r → Fin n → ℂ) → (Fin r → Fin n → ℂ) →
    (Fin k → Fin n → ℂ) → (Fin n → ℂ) → Formalism.REAL.UJ ε → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ
  | _, _, _, rfl, ε, e, f, w, z0, g => Qi ε e f w z0 * uMat g * Qm e f w z0
section Loc
end Loc
section BessLaw
variable {ι : Type} {r k : ℕ}
def sclT (T : ℝ) (j : Fin (k + 1)) : ℂ := if j.val < k then 1 else ((Real.sqrt T : ℝ) : ℂ)
def chAt (T : ℝ) (x : ∀ q : CBlk r, CSpc ι k q) (v : ι) : (WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ) :=
  (fun c => match c with
    | Sum.inl p => (x (Sum.inl (Sum.inl p)) : ι → ℂ) v
    | Sum.inr (Sum.inl (b, j)) => (x (Sum.inl (Sum.inr b)) : ι → Fin (k + 1) → ℂ) v j / sclT T j
    | Sum.inr (Sum.inr p) => (x (Sum.inr (Sum.inl p)) : ι → ℂ) v,
   fun a => (x (Sum.inr (Sum.inr a)) : ι → ℝ) v)
def ph0 (c : (WlocSk.NB.CI k r → ℂ) × (Fin r → ℝ)) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ :=
  WlocSk.NB.phi0 c.1 c.2
def Bk (T : ℝ) : ∀ p : CBlk r, (∀ q : CBlk r, CSpc ι k q) → (∀ q : CBlk r, CSpc ι k q) → CSpc ι k p
  | Sum.inl (Sum.inl p) => fun x y v =>
      WlocSk.NB.shG (ph0 (chAt T x v)) (chAt T y v).1 (Sum.inl p) - (x (Sum.inl (Sum.inl p)) : ι → ℂ) v
  | Sum.inl (Sum.inr b) => fun x y v j =>
      sclT T j * WlocSk.NB.shG (ph0 (chAt T x v)) (chAt T y v).1 (Sum.inr (Sum.inl (b, j))) -
        (x (Sum.inl (Sum.inr b)) : ι → Fin (k + 1) → ℂ) v j
  | Sum.inr (Sum.inl p) => fun x y v =>
      WlocSk.NB.shG (ph0 (chAt T x v)) (chAt T y v).1 (Sum.inr (Sum.inr p)) - (x (Sum.inr (Sum.inl p)) : ι → ℂ) v
  | Sum.inr (Sum.inr a) => fun x y v =>
      WlocSk.NB.shH (ph0 (chAt T x v)) (chAt T y v).1 a - (x (Sum.inr (Sum.inr a)) : ι → ℝ) v
def blkOf (T : ℝ) (M : ι → Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) : ∀ p : CBlk r, CSpc ι k p
  | Sum.inl (Sum.inl p) => fun v => WlocSk.NB.psiC (M v) (Sum.inl p)
  | Sum.inl (Sum.inr b) => fun v j => sclT T j * WlocSk.NB.psiC (M v) (Sum.inr (Sum.inl (b, j)))
  | Sum.inr (Sum.inl p) => fun v => WlocSk.NB.psiC (M v) (Sum.inr (Sum.inr p))
  | Sum.inr (Sum.inr a) => fun v => WlocSk.NB.psiR (M v) a
end BessLaw
section Tri
variable {r k : ℕ}
end Tri
section TriBk
variable {ι : Type} {r k : ℕ}
end TriBk
section Assemble
variable {D : D7} (X : HidaSetting D)
def mX (u : D.what₂.Word) (s : X.B.I.Ginf) (v : InfinitePlace X.B.I.F) :
    Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ :=
  mOf (nX X) (X.B.I.ε v) (eV X v) (ProductExactness.pV X v) (X.wfr u v) (z0v (Tw u) (ProductExactness.zV X u v)) (s v)
end Assemble
section Meas
variable {r k : ℕ}
variable {ι : Type}
end Meas
end Formalism.L2.SG.Pf.NcReal.JX


