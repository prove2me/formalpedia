-- Prove2me | solution 1 for KKP.compression_entry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:00:36.735078+00:00
-- url     : https://prove2.me/submissions/3415133f-a53f-478c-86f2-46c55b0f2481

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness

set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (Q : Matrix n (Fin 2) ℝ) (i j : Fin 2) :
    (Qᵀ * A * Q) i j = (fun k => Q k i) ⬝ᵥ A *ᵥ (fun k => Q k j) := by
  rw [Matrix.mul_assoc]
  rfl
end KKP
