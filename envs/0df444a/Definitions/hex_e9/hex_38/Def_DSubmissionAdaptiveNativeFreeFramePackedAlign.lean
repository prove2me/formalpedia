-- Prove2me | Definitions.hex_e9.hex_38.Def_DSubmissionAdaptiveNativeFreeFramePackedAlign
-- name    : DSubmissionAdaptiveNativeFreeFramePackedAlign
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:44:27.511829+00:00
-- url     : https://prove2.me/theorems/e938e348-6fab-5380-b649-94415f281e37
-- title:
--   D module Submission.AdaptiveNative.FreeFramePackedAlign
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_7b.hex_e1.Def_DSubmissionAdaptiveNativeFreeFrameKernel

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Packed middle addresses of the free endpoint factorization

The low field is exactly the Walsh frequency. The high field is the canonical
residue of the adapted representative. The sign is the frequency paired with
the representative's discarded low field. -/
namespace AdaptiveDFT.FreeFramePackedAlign
open OAI.PowerSaving.Binary Finset
open AdaptiveLabelFrames (Bit)
open LinearPhysicalChartsRAM (Layout representative align)
open LinearPhysicalChartCorrectness (bit Encodes survivor representative_eq)
open FreeFrameKernel (Slice)
noncomputable section

abbrev Head (l : Layout) := Fin l.h
abbrev Tail (l : Layout) := Fin (l.r+l.tailBits+1)
def headIx (l : Layout) (i : Head l) : Fin l.d := ⟨i,by have := i.isLt; dsimp [Layout.d]; omega⟩
def tailIx (l : Layout) (k : Tail l) : Fin l.d := ⟨l.h+k,by have := k.isLt; dsimp [Layout.d]; omega⟩
def rep (l : Layout) (i : ℕ) := representative l.F l.R l.endpoint l.covector i
def freq (l : Layout) (i : ℕ) : Space (Head l) := fun j => bit (i/2%l.F) j
def fields (l : Layout) (i : ℕ) : Space (Head l) × Space (Tail l) :=
  (fun j => bit (i%l.F) j,fun k => bit (i/l.F) k)
def slice (l : Layout) (u : Space (Head l)) (i : ℕ) : Slice (Head l) (Tail l) :=
  ⟨u,(fields l (rep l i)).1,(fields l (rep l i)).2⟩

theorem align_fields (l : Layout) (u : Space (Head l)) (i : ℕ) :
    fields l (align l.F l.R l.endpoint l.covector i).1=(slice l u i).key (freq l i) := by
  have hf : 0<l.F := Nat.two_pow_pos _
  change fields l (i/2%l.F+l.F*(rep l i/l.F))=_
  simp [fields,Slice.key,slice,Nat.mod_eq_of_lt (Nat.mod_lt (i/2) hf),
    Nat.add_mul_div_left _ _ hf,Nat.div_eq_of_lt (Nat.mod_lt (i/2) hf)]
  rfl

theorem align_phase (l : Layout) (u : Space (Head l)) (i : ℕ) :
    ((align l.F l.R l.endpoint l.covector i).2:Bit)=dot (freq l i) (slice l u i).shift :=
  LinearPhysicalChartCorrectness.parity_eq_dot l.h _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- Adding the actual partial-Walsh character to the emitted alignment sign
gives the full source or destination half exponent of the factorization. -/
theorem align_walsh (l : Layout) (u : Space (Head l)) (i : ℕ) :
    dot (freq l i) u+((align l.F l.R l.endpoint l.covector i).2:Bit)=(slice l u i).exponent (freq l i) := by
  rw [align_phase l u]
  rfl

theorem read_head (l : Layout) (x : ℕ) (j : Head l) : (fields l x).1 j=bit x (headIx l j) := by
  change bit (x%2^l.h) j=bit x j
  unfold bit
  rw [Nat.testBit_mod_two_pow]
  simp [j.isLt]
theorem read_tail (l : Layout) (x : ℕ) (k : Tail l) : (fields l x).2 k=bit x (tailIx l k) := by
  change bit (x/2^l.h) k=bit x (l.h+k)
  unfold bit
  simp [Nat.testBit_div_two_pow,Nat.add_comm]

variable {E : Type*} [AddCommGroup E] [Module Bit E]
def flatHead (l : Layout) (u : Space (Head l)) : Space (Fin l.d) := fun j => if h : j.val<l.h then u ⟨j.val,h⟩ else 0
def physRep (l : Layout) (C : (Fin l.d → Bit) ≃ₗ[Bit] E) (v : E) (c : E →ₗ[Bit] Bit) (i : ℕ) : E :=
  LinearAdaptedPivot.synth C v c _ (((i%2:ℕ):Bit),survivor l (i/2/l.F))
def physical (l : Layout) (C : (Fin l.d → Bit) ≃ₗ[Bit] E) (v : E) (c : E →ₗ[Bit] Bit) (u : Space (Head l)) (i : ℕ) : E :=
  C (flatHead l u)+physRep l C v c i

/-- Both pieces of the physical slice reconstruct the canonical coordinates
of the synthesized input using the checked compiler's endpoint masks. -/
theorem full_at (l : Layout) (C : (Fin l.d → Bit) ≃ₗ[Bit] E) (v : E) (c : E →ₗ[Bit] Bit)
    (enc : Encodes l C v c) (u : Space (Head l)) (i : ℕ) (hi : i<l.N) :
    (∀ j, (slice l u i).full (.inl j)=C.symm (physical l C v c u i) (headIx l j)) ∧
    (∀ k, (slice l u i).full (.inr k)=C.symm (physical l C v c u i) (tailIx l k)) := by
  have hr (j : Fin l.d) : bit (rep l i) j=C.symm (physRep l C v c i) j :=
    congrFun (representative_eq C v c enc hi) j
  simp only [physical,map_add,LinearEquiv.symm_apply_apply,Pi.add_apply]
  constructor
  · intro j
    change u j+(fields l (rep l i)).1 j=flatHead l u (headIx l j)+_
    rw [read_head,hr]
    simp [flatHead,headIx,j.isLt]
  · intro k
    change (fields l (rep l i)).2 k=flatHead l u (tailIx l k)+_
    rw [read_tail,hr]
    simp [flatHead,tailIx]

open OAI.PowerSaving.RAM LinearPhysicalRouteRAM in
/-- The sign of the actual two-half physical program consists of both slice
shifts and the reserved native count-bit chirp. -/
theorem compiled_phase (s : Shape) (hs : s.chart.Valid) (x y : ℕ) (hx : x<s.span) (hy : y<s.span)
    (u v : Space (Head s.chart)) :
    let l := s.chart
    let a := active s.J s.K x
    let b := active s.J s.K y
    (((run compileDigit (s.words,l.words)).val.look (join s.span x y) (0,0)).2:Bit) =
      dot (freq l a) (slice l u a).shift+dot (freq l b) (slice l v b).shift+
        ((x/s.J%2:ℕ):Bit)*((y/s.J%2:ℕ):Bit) := by
  intro l a b
  rw [compileDigit_at s hs hx hy,ZMod.natCast_mod,Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  exact congrArg₂ (·+·) (congrArg₂ (·+·) (align_phase l u a) (align_phase l v b)) rfl

end
end AdaptiveDFT.FreeFramePackedAlign


