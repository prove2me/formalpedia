-- Prove2me | solution 1 for CVQKD.Purification.physicalEveEquiv_ket
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:12.696484+00:00
-- url     : https://prove2.me/submissions/74f56d6a-a901-499a-a854-ca695957b88d

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_68.hex_e4.Def_CVQKD_Purification_SeparableTensor
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section

/-! Full, untruncated identification of the four-species physical Fock
space with AB tensor its canonical copy. This interface preserves every
occupation coefficient and is distinct from the earlier two-cutoff wrapper. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexConjugate
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution CVQKD.TraceClass
variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (n : ℕ) (d e : Occupation (ABModes n)) :
    physicalEveEquiv n (occupationKet (pairedOccupation n d e)) =
      eveProduct (occupationKet d) (occupationKet e) := by
  apply lp.ext
  funext a
  apply lp.ext
  funext b
  simp only [physicalEveEquiv_apply, occupationKet_apply, eveProduct_apply,
    lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  have h : pairedOccupation n a b = pairedOccupation n d e ↔ a = d ∧ b = e := by
    rw [← Prod.mk.injEq]
    exact (pairedOccupationEquiv n).injective.eq_iff (a := (a,b)) (b := (d,e))
  simp only [h]
  split_ifs <;> simp_all
