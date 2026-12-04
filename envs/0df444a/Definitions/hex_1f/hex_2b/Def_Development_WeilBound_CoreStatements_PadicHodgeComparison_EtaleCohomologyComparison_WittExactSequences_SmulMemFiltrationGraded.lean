-- Prove2me | Definitions.hex_1f.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SmulMemFiltrationGraded
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SmulMemFiltrationGraded
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:03:23.548836+00:00
-- url     : https://prove2.me/theorems/1f2b65bd-b1ae-5618-9b6b-08bc9ca196bf
-- title:
--   Smul Mem Filtration Graded
-- statement:
--   Definitions and structural lemmas for Smul Mem Filtration Graded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/SmulMemFiltrationGraded.lean

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
namespace CrystallineSemistableComparison.D
open PAlg
variable {l : ℕ} [Fact l.Prime]
theorem fil_succ_le' (A : PAlg l) (n r : ℕ) : A.Fil n (r + 1) ≤ A.Fil n r :=
  Ideal.span_mono fun _ ⟨k, hk, hz⟩ => ⟨k, by omega, hz⟩
def gr (h : RGr l) (A : PAlg l) (n r : ℕ) (z : A.Acr n) (hz : z ∈ A.Fil n r) : A.Un n :=
  Ideal.Quotient.mk _ (A.th (Classical.choose ((h A n r).1 z hz)))
theorem gr_eq (h : RGr l) (A : PAlg l) {n r : ℕ} (z : A.Acr n) (hz : z ∈ A.Fil n r) (x : A.W)
    (hx : z - A.toAcr n x * A.dxi n r ∈ A.Fil n (r + 1)) : gr h A n r z hz = Ideal.Quotient.mk _ (A.th x) := by
  have h0 := Classical.choose_spec ((h A n r).1 z hz)
  show Ideal.Quotient.mk _ (A.th (Classical.choose ((h A n r).1 z hz))) = _
  rw [Ideal.Quotient.eq, ← map_sub]
  apply ((h A n r).2 _).1
  have e : A.toAcr n (Classical.choose ((h A n r).1 z hz) - x) * A.dxi n r =
      (z - A.toAcr n x * A.dxi n r) - (z - A.toAcr n (Classical.choose ((h A n r).1 z hz)) * A.dxi n r) := by
    rw [map_sub]; ring
  rw [e]; exact sub_mem hx h0
theorem gr_spec (h : RGr l) (A : PAlg l) {n r : ℕ} (z : A.Acr n) (hz : z ∈ A.Fil n r) :
    ∃ x : A.W, z - A.toAcr n x * A.dxi n r ∈ A.Fil n (r + 1) ∧ gr h A n r z hz = Ideal.Quotient.mk _ (A.th x) :=
  ⟨_, Classical.choose_spec ((h A n r).1 z hz), rfl⟩
def fv {A : PAlg l} {n r : ℕ} (z : (FilF l n r).obj A) : A.Acr n := z.1
theorem fv_mem {A : PAlg l} {n r : ℕ} (z : (FilF l n r).obj A) : fv z ∈ A.Fil n r := z.2
theorem fv_add {A : PAlg l} {n r : ℕ} (z z' : (FilF l n r).obj A) : fv (z + z') = fv z + fv z' := rfl
theorem fv_zero {A : PAlg l} {n r : ℕ} : fv (0 : (FilF l n r).obj A) = 0 := rfl
theorem gr_zero (h : RGr l) (A : PAlg l) (n r : ℕ) : gr h A n r (fv (0 : (FilF l n r).obj A)) (fv_mem _) = 0 := by
  rw [gr_eq h A _ _ 0 (by rw [fv_zero, map_zero, zero_mul, sub_zero]; exact zero_mem _), map_zero, map_zero]
theorem gr_add (h : RGr l) (A : PAlg l) (n r : ℕ) (z z' : (FilF l n r).obj A) :
    gr h A n r (fv (z + z')) (fv_mem _) = gr h A n r (fv z) (fv_mem z) + gr h A n r (fv z') (fv_mem z') := by
  obtain ⟨x, hx, e⟩ := gr_spec h A (fv z) (fv_mem z)
  obtain ⟨x', hx', e'⟩ := gr_spec h A (fv z') (fv_mem z')
  have hs : fv (z + z') - A.toAcr n (x + x') * A.dxi n r =
      (fv z - A.toAcr n x * A.dxi n r) + (fv z' - A.toAcr n x' * A.dxi n r) := by rw [fv_add, map_add]; ring
  rw [gr_eq h A _ _ (x + x') (by rw [hs]; exact add_mem hx hx'), e, e', map_add, map_add]
def grF (h : RGr l) (A : PAlg l) (n r : ℕ) : (FilF l n r).obj A →+ (UnF l n).obj A where
  toFun z := gr h A n r (fv z) (fv_mem z)
  map_zero' := gr_zero h A n r
  map_add' := gr_add h A n r
def mkF {A : PAlg l} {n r : ℕ} (z : A.Acr n) (hz : z ∈ A.Fil n r) : (FilF l n r).obj A := ⟨z, hz⟩
def grx (h : RGr l) {A : PAlg l} {n r : ℕ} (z : (FilF l n r).obj A) : A.W := Classical.choose ((h A n r).1 (fv z) (fv_mem z))
def incF (A : PAlg l) (n r : ℕ) : (FilF l n (r + 1)).obj A →+ (FilF l n r).obj A where
  toFun z := mkF (fv z) (fil_succ_le' A n r (fv_mem z))
  map_zero' := rfl
  map_add' _ _ := rfl
def fil0Inclusion (A : PAlg l) (n : ℕ) : (FilF l n 0).obj A →+ (AcrF l n).obj A where
  toFun z := fv z
  map_zero' := rfl
  map_add' _ _ := rfl
end CrystallineSemistableComparison.D


