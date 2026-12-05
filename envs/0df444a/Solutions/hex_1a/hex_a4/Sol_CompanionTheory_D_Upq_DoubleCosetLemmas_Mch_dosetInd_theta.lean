-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.dosetInd_theta
-- status  : ACCEPTED   (prove)
-- author  : @miao
-- created : 2026-12-05T15:20:01.214771+00:00
-- url     : https://prove2.me/submissions/a557cc22-9819-4d61-9eaa-dc9bed95a208

import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeDeterminesSphericalHeckeCharacterGL
import Definitions.hex_40.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SatakeVectorIffInverseDoubleCosetsStatement
import Definitions.hex_14.hex_c9.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_DosetIndMemMtSub
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.WeylGL
open GlobalTheory.LFun.SatCompare GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.SplitHecke (IntM GInt Hk Reps tr yw nKer)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}

namespace CompanionTheoryMchLocal
open Formalism.UG Reformulated.TransposeInverseTheory
variable {A : Type} [CommRing A] {B : Type} [Field B] {n : Type} [Fintype n] [DecidableEq n]
theorem bc_transposeInv (φ : A →+* B) (g : GL n A) :
    Formalism.UG.bc φ (transposeInv g) = transposeInv (Formalism.UG.bc φ g) := by
  change (Units.map (RingHom.mapMatrix φ).toMonoidHom) (transposeInvFun g) =
    transposeInvFun ((Units.map (RingHom.mapMatrix φ).toMonoidHom) g)
  apply Units.ext
  ext i j
  simp [transposeInvFun, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transpose_apply,
    Matrix.transpose_map]

theorem transposeInv_mem_GLint (O : Subring B) {g : GL n B}
    (hg : g ∈ Formalism.UG.GLint n O) : transposeInv g ∈ Formalism.UG.GLint n O := by
  change g ∈ (Formalism.UG.bc O.subtype).range at hg
  rcases hg with ⟨u, hu⟩
  change Formalism.UG.bc O.subtype u = g at hu
  rw [← hu, ← bc_transposeInv]
  exact ⟨transposeInv u, rfl⟩
end CompanionTheoryMchLocal

private theorem theta_mem_local {m : ℕ} (g : GL (Fin m) (Cv v)) :
    g ∈ KGL v m ↔ theta m g ∈ KGL v m := by
  change g ∈ Formalism.UG.GLint (Fin m) (Ov K v) ↔
    theta m g ∈ Formalism.UG.GLint (Fin m) (Ov K v)
  constructor
  · exact CompanionTheoryMchLocal.transposeInv_mem_GLint (Ov K v)
  · intro hg
    have h := CompanionTheoryMchLocal.transposeInv_mem_GLint (Ov K v) hg
    have ht : theta m (theta m g) = g := (theta m).left_inv g
    change theta m (theta m g) ∈ Formalism.UG.GLint (Fin m) (Ov K v) at h
    rw [ht] at h
    exact h

theorem solution {m : ℕ} (g : GL (Fin m) (Cv v)) :
    dosetInd ℂ (KGL v m) g ∘ theta m = dosetInd ℂ (KGL v m) (theta m g) := by
  classical
  funext x
  have hmem :
      theta m x ∈ DoubleCoset.doubleCoset g (KGL v m : Set (GL (Fin m) (Cv v)))
        (KGL v m : Set (GL (Fin m) (Cv v))) ↔
      x ∈ DoubleCoset.doubleCoset (theta m g) (KGL v m : Set (GL (Fin m) (Cv v)))
        (KGL v m : Set (GL (Fin m) (Cv v))) := by
    rw [DoubleCoset.mem_doubleCoset, DoubleCoset.mem_doubleCoset]
    constructor
    · rintro ⟨a, ha, b, hb, hx⟩
      refine ⟨theta m a, (theta_mem_local a).mp ha, theta m b,
        (theta_mem_local b).mp hb, ?_⟩
      calc
        x = theta m (theta m x) := ((theta m).left_inv x).symm
        _ = theta m (a * g * b) := congrArg (theta m) hx
        _ = theta m a * theta m g * theta m b := by simp [map_mul, mul_assoc]
    · rintro ⟨a, ha, b, hb, hx⟩
      refine ⟨theta m a, (theta_mem_local a).mp ha, theta m b,
        (theta_mem_local b).mp hb, ?_⟩
      calc
        theta m x = theta m (a * theta m g * b) := congrArg (theta m) hx
        _ = theta m a * theta m (theta m g) * theta m b := by simp [map_mul, mul_assoc]
        _ = theta m a * g * theta m b := by
          have ht : theta m (theta m g) = g := (theta m).left_inv g
          rw [ht]
  change Set.indicator
      (DoubleCoset.doubleCoset g (KGL v m : Set (GL (Fin m) (Cv v)))
        (KGL v m : Set (GL (Fin m) (Cv v))))
      (fun _ => (1 : ℂ)) (theta m x) =
    Set.indicator
      (DoubleCoset.doubleCoset (theta m g) (KGL v m : Set (GL (Fin m) (Cv v)))
        (KGL v m : Set (GL (Fin m) (Cv v))))
      (fun _ => (1 : ℂ)) x
  rw [Set.indicator_apply, Set.indicator_apply, hmem]

#print axioms solution
