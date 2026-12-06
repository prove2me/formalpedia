-- Prove2me | Definitions.hex_2a.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_HkEqUOp
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_HkEqUOp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T01:03:15.536686+00:00
-- url     : https://prove2.me/theorems/2a141c35-6a4e-5c8b-b727-e9f4abc475a9
-- title:
--   Hk Eq UOp
-- statement:
--   Definitions and structural lemmas for Hk Eq UOp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/SignatureIntegrality/SignatureTorusFixedPoints/HkEqUOp.lean

import Definitions.hex_55.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_UnitaryHyperbolicOrbitCount
import Definitions.hex_19.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_LevelTorusLeTorus
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_FinFacts
import Definitions.hex_48.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_SignatureTorusFixedPoints_FactJ
import Definitions.hex_59.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwLeviMul
import Definitions.hex_2b.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHkApply
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_8f.hex_c1.Thm_UpperTheory_V_Hi_GlAx_conj_low
import Theorems.hex_5d.hex_22.Thm_UpperTheory_V_Hi_GlAx_conj_up
import Theorems.hex_0a.hex_51.Thm_UpperTheory_V_Hi_GlAx_uniq
import Theorems.hex_f8.hex_61.Thm_UpperTheory_V_Z_Sym_Sig_Lev_N_le
import Theorems.hex_0c.hex_3e.Thm_UpperTheory_V_Z_Sym_Sig_Lev_Nm_le
import Theorems.hex_0f.hex_13.Thm_UpperTheory_V_Z_Sym_Sig_Lev_dg_mem
import Theorems.hex_d6.hex_7a.Thm_UpperTheory_V_Z_Sym_Sig_factJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools UpperTheory.V.Z.Sym.Sig
section Gen
variable {G : Type} [Group G]
end Gen
section Lin
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
def lf (V : Lev k) (n : ℕ) : LeviFact (V.J n) where
  Uf := unipB k (Fin n)
  Mf := (diagT k (Fin n)).range
  Lf := (unipB k (Fin n)).comap (GlobalTheory.CuspRep.invT n k)
  M_U := by
    rintro _ ⟨t, rfl⟩ u hu
    exact GlAx.conj_up t hu
  M_L := by
    rintro _ ⟨t, rfl⟩ l hl
    exact GlAx.conj_low t hl
  uniq := by
    rintro u hu _ ⟨t, rfl⟩ l hl h
    exact GlAx.uniq t hu hl h
  fact g hg := by
    obtain ⟨a, ha, _, ⟨s, hs, rfl⟩, b, hb, rfl⟩ := (factJ k V n).1 g hg
    exact ⟨a, ⟨ha.1, V.N_le ha⟩, diagT k (Fin n) s, ⟨⟨s, rfl⟩, V.dg_mem fun i => hs i trivial⟩, b,
      ⟨hb.1, V.Nm_le hb⟩, rfl⟩
end Lin
end


