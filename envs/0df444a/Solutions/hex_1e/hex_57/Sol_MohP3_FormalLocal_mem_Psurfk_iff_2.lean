-- Prove2me | solution 2 for MohP3.FormalLocal.mem_Psurfk_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:37:50.945745+00:00
-- url     : https://prove2.me/submissions/a63f0fae-f964-4e5f-b113-444a96f1ef0b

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
  exact Iff.rfl
