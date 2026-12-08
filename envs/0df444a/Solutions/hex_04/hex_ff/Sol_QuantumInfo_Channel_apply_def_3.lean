-- Prove2me | solution 3 for QuantumInfo.Channel.apply_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:38:58.317488+00:00
-- url     : https://prove2.me/submissions/155d5bc3-c392-4d9e-8def-e2b71e941fdb

module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_51.hex_58.Def_KnillLaflammeLean_QuantumInfo_Channel
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexOrder
open QuantumInfo
open QuantumInfo.Channel
variable {n m ι : Type*} [Fintype n] [Fintype m] [Fintype ι] [DecidableEq n]
theorem solution (Φ : Channel n m ι) (ρ : Matrix n n ℂ) :
    Φ.apply ρ = ∑ i : ι, Φ.kraus i * ρ * (Φ.kraus i)ᴴ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold kraus; first | rfl | simp_all | ring | omega | grind | aesop)
