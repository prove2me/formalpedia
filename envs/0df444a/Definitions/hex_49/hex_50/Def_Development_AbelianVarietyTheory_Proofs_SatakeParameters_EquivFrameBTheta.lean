-- Prove2me | Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:10:41.652828+00:00
-- url     : https://prove2.me/theorems/4950b5e4-53b5-5f19-beb7-d7fe14747a00
-- title:
--   Equiv Frame BTheta
-- statement:
--   Definitions and structural lemmas for Equiv Frame BTheta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EquivFrameBTheta.lean

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd
import Theorems.hex_aa.hex_f4.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_aeval
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Finset
noncomputable section
namespace GlobalTheory.FrameB
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc] (j : ℕ)
def frF (W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc)
    (y : Σ v : Fin (X.Fl.Pj (j + 1)).nV, Fin ((X.Fl.Pj (j + 1)).n' v) × (Fin ((X.Fl.Pj (j + 1)).m + 1) × Fin ((X.Fl.Pj (j + 1)).m + 1))) :
    XspC (X.Pj (j + 1)) Kc :=
  ∑ b : Fin (NN X.G.P.m X.t (j + 1)), MvPolynomial.C (W y.1 y.2.1 (Fin.cast (rankJ X (j + 1)) y.2.2.1) b) *
    MvPolynomial.X ⟨y.1, (y.2.1, (Fin.cast (rankJ X (j + 1)).symm b, y.2.2.2))⟩
def tau0 (W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc) :
    XspC (X.Pj (j + 1)) Kc →ₐ[Kc] XspC (X.Pj (j + 1)) Kc :=
  MvPolynomial.aeval (frF X Kc j W)
def mapT (W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc) :
    DA X Kc j →+* DA X Kc j :=
  MvPolynomial.map (tau0 X Kc j W : XspC (X.Pj (j + 1)) Kc →+* XspC (X.Pj (j + 1)) Kc)
variable (W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc)
end GlobalTheory.FrameB
namespace GlobalTheory.FrameB
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc] (j : ℕ)
def thU (U : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc) :
    DA X Kc j →ₐ[XspC (X.Pj (j + 1)) Kc] DA X Kc j :=
  MvPolynomial.aeval fun z => (dMat X Kc j z.1 z.2.1 * (U z.1 z.2.1).map (cD X Kc j)) z.2.2.1 z.2.2.2
variable (U W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc)
end GlobalTheory.FrameB
namespace GlobalTheory.FrameB
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc] (j : ℕ)
  (U W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc)
  (κ : ∀ v : X.Pl, Fin (X.G.P.n' v) → Kc)
def FrRel : Prop :=
  ∀ (v : X.Pl) (s : Fin (X.G.P.n' v)),
    (¬ IsOddPos s → U v s = W v s) ∧ (IsOddPos s → (U v s).transpose = κ v s • (W v s).adjugate)
def sg (v : X.Pl) (s : Fin (X.G.P.n' v)) : Kc := if IsOddPos s then κ v s ^ (NN X.G.P.m X.t j - 1) else 1
variable {X Kc j U W κ}
def sS (X : Sys p) (Kc : Type) [Field Kc] (j : ℕ) (κ : ∀ v : X.Pl, Fin (X.G.P.n' v) → Kc) : Kc :=
  ∏ b : (Σ v : X.Pl, Fin (X.G.P.n' v)),
    if IsOddPos b.2 then (κ b.1 b.2 ^ (NN X.G.P.m X.t j - 1)) ^
      ((NN X.G.P.m X.t j : ℤ) * cMu X j b.1 b.2 - szMu X j b.1 b.2).toNat else 1
end GlobalTheory.FrameB
namespace GlobalTheory.FrameB
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {Kc : Type} [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc] {j : ℕ}
  {U W : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc}
  {κ : ∀ v : X.Pl, Fin (X.G.P.n' v) → Kc}
variable (X Kc j W κ) in

def kN : Kc := ∏ v : X.Pl, ∏ s : Fin (X.G.P.n' v),
  if IsOddPos s then ((W v s).det⁻¹) ^ (exY X j v s).toNat * (κ v s ^ NN X.G.P.m X.t j) ^ (exT X j v s).toNat else 1
variable (X Kc j W κ) in

def kD : Kc := ∏ v : X.Pl, ∏ s : Fin (X.G.P.n' v),
  if IsOddPos s then ((W v s).det⁻¹) ^ (-exY X j v s).toNat * (κ v s ^ NN X.G.P.m X.t j) ^ (-exT X j v s).toNat else 1
end GlobalTheory.FrameB
namespace GlobalTheory.FrameB
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {Kc : Type} [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc] {j : ℕ}
end GlobalTheory.FrameB
namespace GlobalTheory.FrameB
open Formalism.L2.KerInert.SecondKernelHermitian
section VOfShape
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {D : Formalism.BasicNotions.D7} (Kc : Type) [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc]
  (fd : Formalism.L2.PairingIndexBounds.F.FData X D) (c : Kc) (j : ℕ) (La' : X.Lt (j + 1))
def mk (v : X.Pl) (s : Fin (X.G.P.n' v)) : Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc :=
  mAt X Kc (j + 1) v s (fd.frM (j + 1) La' v)
def uV (v : X.Pl) (s : Fin (X.G.P.n' v)) : Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc :=
  if IsOddPos s then c • (mAt X Kc (j + 1) v s (fd.frM (j + 1) La' v)⁻¹).transpose else c • mk Kc fd j La' v s
def wV (v : X.Pl) (s : Fin (X.G.P.n' v)) : Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc :=
  if IsOddPos s then mk Kc fd j La' v s else c • mk Kc fd j La' v s
def kV (v : X.Pl) (s : Fin (X.G.P.n' v)) : Kc :=
  if IsOddPos s then c * (mk Kc fd j La' v s).det⁻¹ else 1
variable {Kc fd c j La'} (hF : ∀ v, IsUnit (fd.frM (j + 1) La' v).det) (hc : c ≠ 0)
include hF
include hc
end VOfShape
end GlobalTheory.FrameB
namespace GlobalTheory.FrameB
open Formalism.L2.KerInert.SecondKernelHermitian
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {D : Formalism.BasicNotions.D7}
def tauV (Kc : Type) [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc] (fd : Formalism.L2.PairingIndexBounds.F.FData X D) (c : Kc)
    (j : ℕ) (La' : X.Lt (j + 1)) : XspC (X.Pj (j + 1)) Kc →ₗ[Kc] XspC (X.Pj (j + 1)) Kc :=
  (sS X Kc j (kV Kc fd c j La') * kN X Kc j (wV Kc fd c j La') (kV Kc fd c j La') *
      (kD X Kc j (wV Kc fd c j La') (kV Kc fd c j La'))⁻¹) • (tau0 X Kc j (wV Kc fd c j La')).toLinearMap
end GlobalTheory.FrameB
namespace GlobalTheory.FrameB
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelSeries
  Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelHermitian
end GlobalTheory.FrameB


