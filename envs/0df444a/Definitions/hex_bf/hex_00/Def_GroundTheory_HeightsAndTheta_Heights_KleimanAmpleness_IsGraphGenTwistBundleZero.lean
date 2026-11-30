-- Prove2me | Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T23:10:33.981004+00:00
-- url     : https://prove2.me/theorems/bf00625e-6c4b-45ac-b68e-2341b63bd064
-- title:
--   Is Graph Gen Twist Bundle Zero
-- statement:
--   Definitions and structural lemmas for Is Graph Gen Twist Bundle Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsGraphGenTwistBundleZero.lean

import Mathlib
import Definitions.hex_2e.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AlgebraMapMemChartRingLine
import Definitions.hex_4d.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_EqZeroOrIsHomogeneousOfMemPolyPiece
import Definitions.hex_2a.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsFieldSubalgebraSelf
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
section Core
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
def powMulMem (A : Subalgebra S Ω) (e : Ω) (he : e ∈ A) : Subalgebra S Ω where
  carrier := {r | ∃ M : ℕ, e ^ M * r ∈ A}
  mul_mem' := by
    rintro a b ⟨M, hM⟩ ⟨M', hM'⟩
    refine ⟨M + M', ?_⟩
    have := A.mul_mem hM hM'
    convert this using 1
    ring
  one_mem' := ⟨0, by simpa using A.one_mem⟩
  add_mem' := by
    rintro a b ⟨M, hM⟩ ⟨M', hM'⟩
    refine ⟨M + M', ?_⟩
    have := A.add_mem (A.mul_mem (A.pow_mem he M') hM) (A.mul_mem (A.pow_mem he M) hM')
    convert this using 1
    ring
  zero_mem' := ⟨0, by simpa using A.zero_mem⟩
  algebraMap_mem' r := ⟨0, by simpa using A.algebraMap_mem r⟩
def mulMemIdeal (A : Subalgebra S Ω) (r : Ω) : Ideal A where
  carrier := {a | (a : Ω) * r ∈ A}
  add_mem' := by
    intro a b ha hb
    simpa [add_mul] using A.add_mem ha hb
  zero_mem' := by simpa using A.zero_mem
  smul_mem' := by
    intro c a ha
    simpa [smul_eq_mul, mul_assoc] using A.mul_mem c.2 ha
end Core
section Graph
variable {Ω : Type} {N m : ℕ}
abbrev graphIdx (N m : ℕ) : Unit ⊕ Unit → Type :=
  Sum.elim (fun _ : Unit => Fin (N + 1)) (fun _ : Unit => Fin m)
def graphVec (x : Fin (N + 1) → Ω) (s : Fin m → Ω) : (Σ k, graphIdx N m k) → Ω :=
  IndefiniteRowSideFullHecke.Kleiman2.joinVec (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (IndefiniteRowSideFullHecke.Kleiman2.oneBlock s)
abbrev baseBlock : Unit ⊕ Unit := Sum.inl ()
def graphDeg (n : ℤ) : Unit ⊕ Unit → ℤ := Sum.elim (fun _ => -n) (fun _ => 1)
def graphChart (i : Fin (N + 1)) (j : Fin m) : ∀ k, graphIdx N m k :=
  IndefiniteRowSideFullHecke.Kleiman2.joinChart (fun _ : Unit => i) (fun _ : Unit => j)
variable (S : Type) [CommRing S] [Field Ω] [Algebra S Ω]
abbrev graphRing (x : Fin (N + 1) → Ω) (s : Fin m → Ω) (i : Fin (N + 1)) (j : Fin m) : Subalgebra S Ω :=
  chartRingOver S (graphVec x s) (graphChart i j)
variable {S}
end Graph
section Sections
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N m : ℕ} {x : Fin (N + 1) → Ω}
def IsGraphGen (Q : Kleiman.LineBundle S x) (n : ℤ) (s : Fin m → Ω) : Prop :=
  ∀ I, Submodule.span (Kleiman.chartRing S x I) (Set.range s) = (Q.twist (Kleiman.twistSys S x n)).sub I
end Sections
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


