-- Prove2me | Definitions.hex_b3.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsHaarStabilizer
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T09:08:19.606082+00:00
-- url     : https://prove2.me/theorems/b3f11554-8176-56f7-92f4-838da60bf89a
-- title:
--   Exists Haar Stabilizer
-- statement:
--   Definitions and structural lemmas for Exists Haar Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ExistsHaarStabilizer.lean

import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.StabilizerDisintegration
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
def lowP {m : ℕ} (w : Equiv.Perm (Fin m)) (y : C2.LPidx w → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  C2.lowOf (fun q : C2.LPidx w => q.1) y
def lowS {m : ℕ} (w : Equiv.Perm (Fin m)) (x : C2.Lstidx w → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  C2.lowOf (fun q : C2.Lstidx w => q.1) x
def utc {m : ℕ} (u : Matrix (Fin m) (Fin m) ℂ) : G.UT m → ℂ := fun q => u q.1.1 q.1.2
def lsc {m : ℕ} (w : Equiv.Perm (Fin m)) (l : Matrix (Fin m) (Fin m) ℂ) : C2.Lstidx w → ℂ := fun q => l q.1.1 q.1.2
def SplitUT : Prop :=
  ∀ (m : ℕ) (w : Equiv.Perm (Fin m)), ∃ e : ((C2.Lstidx w → ℂ) × (C2.LPidx w → ℂ)) ≃ᵐ (G.UT m → ℂ),
    MeasurePreserving e volume volume ∧ ∀ p, G.upper (e p) = (lowS w p.1)ᴴ * (lowP w p.2)ᴴ
def UTLeft : Prop :=
  ∀ (m : ℕ) (a : Matrix (Fin m) (Fin m) ℂ), a ∈ C2.UTset m →
    MeasurePreserving (fun u : G.UT m → ℂ => utc (a * G.upper u)) volume volume
def LstLeft : Prop :=
  ∀ (m : ℕ) (w : Equiv.Perm (Fin m)) (d : Fin m → ℂ), (∀ a, d a ≠ 0) → ∀ x0 : C2.Lstidx w → ℂ,
    MeasurePreserving (fun x : C2.Lstidx w → ℂ => lsc w (lowS w x0 * lowS w x)) volume volume ∧
    ∀ x, lowS w x0 * lowS w x = lowS w (lsc w (lowS w x0 * lowS w x))
def MinorsLU : Prop :=
  ∀ (r : ℕ) (L M U : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ), L ∈ C2.LTset (r + 1) → U ∈ C2.UTset (r + 1) →
    (L * M * U).det = M.det ∧
      ((L * M * U).submatrix Fin.castSucc Fin.castSucc).det = (M.submatrix Fin.castSucc Fin.castSucc).det
def PhiTopCoords : Prop :=
  ∀ (m : ℕ) (σ w : Equiv.Perm (Fin m)) (d d' : Fin m → ℂ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Φ : G.Mat m → V), (∀ a, d' a ≠ 0) → U.hMat σ d = C2.monoP w d' →
    U.PhiTop (p := m) (s := 0) U.betaU σ d Φ (fun x => x.elim0) =
      ∫ q : (C2.LPidx w → ℂ) × (G.UT m → ℂ),
        (C2.psiC cStd (C2.simpleUp (lowP w q.1)ᴴ) * star (C2.psiC cStd (C2.simpleUp (G.upper q.2)))) •
          Φ (Matrix.of.symm (lowP w q.1 * C2.monoP w d' * G.upper q.2))
def ExistsHaarStabilizer : Prop :=
  ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ), C2.StdZ k r z → ∃ μ0 : Measure (Mt k r), B.IsHaarOn (C2.N0set k r z) μ0
def DisintN : Prop :=
  ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ), C2.StdZ k r z → ∀ μ0 μN : Measure (Mt k r),
    B.IsHaarOn (C2.N0set k r z) μ0 → B.IsHaarOn (Nset k r) μN →
    ∃ c : NNReal, 0 < c ∧ μN = c • ((volume : Measure (G.UT (r + 1) → ℂ)).prod μ0).map
      (fun p => Matrix.of.symm (C2.tauM k r z (G.upper p.1) * Matrix.of p.2))
end
end Formalism.FourierDecayAlt.P.StabilizerDisintegration


