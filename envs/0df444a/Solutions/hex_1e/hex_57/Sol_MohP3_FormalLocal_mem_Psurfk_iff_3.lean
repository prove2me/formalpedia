-- Prove2me | solution 3 for MohP3.FormalLocal.mem_Psurfk_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:50:06.511918+00:00
-- url     : https://prove2.me/submissions/eea622ed-b78f-4a17-a2b7-b9549d6aa0cf

module
public import Definitions.hex_a7.hex_35.Def_MohP3_Generation
public import Definitions.hex_a8.hex_f0.Def_MohP3_Ara
public import Definitions.hex_d7.hex_a9.Def_MohP3_MvPowerSeriesAux
public import Definitions.hex_da.hex_92.Def_MohP3_HeightLocal
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MvPowerSeries
open MohP3 MohP3.FormalLocal
variable (k : Type*) [Field k] [CharZero k]
omit [CharZero k]
theorem solution {g : Sk k} : g ∈ Psurfk k ↔ sigmaS k g = 0 := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Psurfk; try unfold sigmaS; first | tauto | simp_all | grind | aesop)
