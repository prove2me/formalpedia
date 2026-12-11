-- Prove2me | Definitions.hex_53.hex_7b.Def_SQChunk074ki
-- name    : SQChunk074ki
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:25:51.283357+00:00
-- url     : https://prove2.me/theorems/537bcc89-e396-59dc-9c1d-4834713f6cc5
-- title:
--   SQChunk074ki
-- statement:
--   SQChunk074ki is a chunk of the square-exponent matrix development, importing only the published server module Def_SQChunk074kh. It gives a common domain for bounds uniform in the host and block counts. $$\mathrm{noncomputable\ section}$$ The Case structure and its basic notation are constructed verbatim from the keeper body. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074kh (job 36267319 PUBLISHED run452); body verbatim from keeper 074ki (envelope audited: sole import kh, kh chain transitive); maxHeartbeats absent.

import Definitions.hex_b6.hex_ba.Def_SQChunk074kh

set_option autoImplicit false

/-! # A common domain for bounds uniform in the host and block counts -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase
open Assembly Packing

structure Case (F : Type) [Field F] (b d : ℕ) where
  x : Wire
  y : Wire
  S : Setup F x y
  T : Template F
  R : Budget
  w : ℕ
  r : ℕ
  u : ℕ
  v : ℕ
  K : ℕ
  σ : ℝ
  h : Input S T R w r b u v d K σ

namespace Case
variable {F : Type} [Field F] {b d : ℕ} (i : Case F b d)

abbrev m := i.T.scheme.m
abbrev height := i.T.scheme.h
abbrev a := i.height - i.r
abbrev n := i.height - i.a
abbrev base := Phase.base i.S i.r i.R
abbrev rate := Phase.rate i.S i.T i.r i.R
abbrev short := Phase.short i.S i.T i.r i.R
abbrev long := 100 + i.w + i.short

theorem n_eq : i.n = i.r := Nat.sub_sub_self i.h.group

private theorem nonneg (i : Case F b d) : 0 ≤ 2 ^ i.r ∧ 0 ≤ 2 ^ i.S.discount ∧ 0 ≤ 2 ^ i.T.scheme.e :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem base_two : 2 ≤ i.base := by unfold base Phase.base; have := nonneg i; omega
theorem base_rate : i.base ≤ i.rate := by unfold rate Phase.rate base; have := nonneg i; omega
theorem rate_short : i.rate ≤ i.short := by unfold short Phase.short rate; omega
theorem short_long : i.short ≤ i.long := Nat.le_add_left ..
theorem rate_two : 2 ≤ i.rate := i.base_two.trans i.base_rate
theorem short_two : 2 ≤ i.short := i.rate_two.trans i.rate_short
theorem long_two : 2 ≤ i.long := i.short_two.trans i.short_long

abbrev Base (f : Case F b d → ℕ) := Poly base f
abbrev Rate (f : Case F b d → ℕ) := Poly rate f
abbrev Short (f : Case F b d → ℕ) := Poly short f
abbrev Long (f : Case F b d → ℕ) := Poly long f

variable {f : Case F b d → ℕ}
theorem Base.rate (h : Base f) : Rate f := h.grow base_rate
theorem Rate.short (h : Rate f) : Short f := h.grow rate_short
theorem Short.long (h : Short f) : Long f := h.grow short_long

local notation "I" => Case F b d

theorem base_const (c : ℕ) : Base (fun _ : I => c) := Poly.const base_two c
theorem rate_const (c : ℕ) : Rate (fun _ : I => c) := Poly.const rate_two c
theorem short_const (c : ℕ) : Short (fun _ : I => c) := Poly.const short_two c
theorem long_const (c : ℕ) : Long (fun _ : I => c) := Poly.const long_two c

theorem blocks : Base (fun i : I => 2 ^ i.r) :=
  Poly.of_le base_two (fun i => by unfold base Phase.base; have := nonneg i; omega)
theorem levels : Base (fun i : I => i.S.h) :=
  Poly.of_le base_two (fun i => by unfold base Phase.base; have := nonneg i; omega)
theorem units : Base (fun i : I => Nat.clog 2 (1 + i.S.U)) :=
  Poly.of_le base_two (fun i => by unfold base Phase.base; have := nonneg i; omega)
theorem discount : Base (fun i : I => 2 ^ i.S.discount) :=
  Poly.of_le base_two (fun i => by unfold base Phase.base; have := nonneg i; omega)
theorem load : Base (fun i : I => i.R.load) :=
  Poly.of_le base_two (fun i => by unfold base Phase.base; have := nonneg i; omega)
theorem lanes : Base (fun i : I => i.S.d) :=
  Poly.of_le base_two (fun i => by unfold base Phase.base; have := nonneg i; omega)
theorem spans : Rate (fun i : I => 2 ^ i.T.scheme.e) :=
  Poly.of_le rate_two (fun i => by unfold rate Phase.rate; have := nonneg i; omega)
theorem lengths : Rate (fun i : I => Nat.clog 2 (1 + i.T.scheme.ℓ)) :=
  Poly.of_le rate_two (fun i => by unfold rate Phase.rate; have := nonneg i; omega)
theorem counters : Short (fun i : I => i.T.count) :=
  Poly.of_le short_two (fun i => by unfold short Phase.short; omega)
theorem bits : Short (fun i : I => i.T.scheme.ℓ) :=
  Poly.of_le short_two (fun i => by unfold short Phase.short; omega)
theorem tags : Short (fun i : I => i.R.tag) :=
  Poly.of_le short_two (fun i => by unfold short Phase.short; omega)
theorem world : Long (fun i : I => i.w) :=
  Poly.of_le long_two (fun i => by unfold long; omega)
theorem hosts : Long (fun i : I => i.m) :=
  ((long_const 2).mul world).mono (fun i => (Nat.le_add_right ..).trans i.h.upper)
theorem groups : Base (fun i : I => i.a) :=
  levels.mono fun i => (Nat.sub_le ..).trans i.h.height
theorem tiles : Base (fun i : I => 2 ^ i.n) := by simpa only [n_eq] using (blocks : Base (fun i : I => _))
theorem slots : Base (fun i : I => 2 ^ i.T.scheme.d) :=
  (base_const (2 ^ d)).mono fun i => Nat.pow_le_pow_right (by decide) i.h.degree

end Case
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase
end

/-!
# Charges on host addresses and short block records

Multiplication by a short quantity is allowed in both terms of the
budget. Multiplication by the world size is confined to the first.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case
variable {F : Type} [Field F] {b d : ℕ}
local notation "I" => Case F b d

def Mixed (j f : I → ℕ) : Prop :=
  ∃ k : ℕ, ∀ i, f i ≤ 2 ^ (j i) * i.long ^ k + 2 ^ (j i + i.height) * i.short ^ k

abbrev Cost (f : I → ℕ) := Mixed m f
abbrev Row (f : I → ℕ) := Mixed (fun _ => 0) f

variable {j f g n : Case F b d → ℕ}

namespace Mixed

theorem mono (h : Mixed j f) (hg : ∀ i, g i ≤ f i) : Mixed j g :=
  let ⟨k, hk⟩ := h
  ⟨k, fun i => (hg i).trans (hk i)⟩

theorem add (h : Mixed j f) (h' : Mixed j g) : Mixed j (fun i => f i + g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨max l k + 1, fun i => (Nat.add_le_add (hl i) (hk i)).trans ?_⟩
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.long_two ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.short_two ..))

theorem mul (h : Mixed j f) (h' : Short g) : Mixed j (fun i => f i * g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'.bound
  refine ⟨l + k, fun i => (Nat.mul_le_mul (hl i) (hk i)).trans ?_⟩
  simp only [add_mul, mul_assoc, pow_add]
  gcongr
  exact i.short_long

theorem left (h : Mixed j f) (h' : Short g) : Mixed j (fun i => g i * f i) :=
  (h.mul h').mono fun _ => le_of_eq (mul_comm ..)

theorem scale (h : Mixed j f) (k : ℕ) : Mixed j (fun i => k * f i) := h.left (short_const k)

theorem long (j : I → ℕ) (h : Long f) : Mixed j (fun i => 2 ^ (j i) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_right ..)⟩

theorem short (j : I → ℕ) (h : Short f) : Mixed j (fun i => 2 ^ (j i + i.height) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_left ..)⟩

end Mixed

theorem Long.row (h : Long f) : Row f := by
  simpa only [pow_zero, one_mul] using Mixed.long (fun _ => 0) h

theorem Short.blocks (h : Short f) : Row (fun i => 2 ^ i.height * f i) := by
  simpa only [zero_add] using Mixed.short (fun _ => 0) h

theorem Short.groups (h : Short f) : Row (fun i => 2 ^ i.a * f i) :=
  h.blocks.mono (fun i => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))

theorem Row.hosts (h : Row f) : Cost (fun i => 2 ^ i.m * f i) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun i => ?_⟩
  simpa only [pow_zero, one_mul, zero_add, mul_add, ← mul_assoc, ← pow_add] using Nat.mul_le_mul_left (2 ^ i.m) (hk i)

theorem Row.expand (h : Row f) (h' : Short (fun i => 2 ^ n i)) :
    Cost (fun i => 2 ^ (i.m + n i) * f i) := by
  simpa only [pow_add, mul_assoc] using Row.hosts (h.left h')

theorem Row.cost (h : Row f) : Cost f :=
  h.hosts.mono fun _ => Nat.le_mul_of_pos_left _ (by positivity)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase.Case
end


