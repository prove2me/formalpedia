-- Prove2me | solution 2 for QuantumInfo.Channel.apply_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:39:54.920623+00:00
-- url     : https://prove2.me/submissions/9f2aca71-2fe8-4e53-a79e-f3e9a078e18b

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
  rfl
