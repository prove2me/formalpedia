-- Prove2me | solution 1 for SimpleOmega94.formalOmega_square_eq_matMulExp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:52:19.785488+00:00
-- url     : https://prove2.me/submissions/32d1d42e-338c-4657-beaa-4b98d9151178

import Definitions.hex_07.hex_5d.Def_OAI_SpectralBooks_MatrixExponent
import Definitions.hex_f6.hex_7f.Def_mme_omega
import Theorems.hex_63.hex_48.Thm_SimpleOmega94_formalOmega_square_le_matMulExp
import Theorems.hex_8b.hex_db.Thm_SimpleOmega94_matMulExp_le_formalOmega_square

set_option autoImplicit false

universe u

theorem solution (F : Type u) [Field F] :
    OAI.LinearAlgebra.SpectralBooks.formalOmega F 1 1 1 = MME.matMulExp F :=
  le_antisymm
    (SimpleOmega94.formalOmega_square_le_matMulExp F)
    (SimpleOmega94.matMulExp_le_formalOmega_square F)
