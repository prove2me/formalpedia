-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Loc.PS.cls_ml
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:28:46.598145+00:00
-- url     : https://prove2.me/submissions/d7064a72-30ab-4c21-948f-3e5cf6e24e9e

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
import Definitions.hex_ab.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_LatCls
import Definitions.hex_d2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_MemCOfInt
import Theorems.hex_f9.hex_de.Thm_UpperTheory_V_Z_Sym_Loc_PS_ml_mul
import Theorems.hex_70.hex_ac.Thm_UpperTheory_V_Z_Sym_Loc_PS_mem_cls

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PS
open QuadraticAlgebra
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {τ : K}
namespace UpperTheory.V.Z.Sym.Loc.PS
theorem _root_.solution (z : (Etau K τ)ˣ) (S : Set (Etau K τ)) : ml z '' cls τ S = cls τ (ml z S) := by
  ext S'
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨s, rfl⟩ := mem_cls.1 hT
    exact mem_cls.2 ⟨s, by rw [← ml_mul, ← ml_mul, mul_comm]⟩
  · intro hS'
    obtain ⟨s, rfl⟩ := mem_cls.1 hS'
    exact ⟨ml (sc τ s) S, mem_cls.2 ⟨s, rfl⟩, by rw [← ml_mul, ← ml_mul, mul_comm]⟩
end UpperTheory.V.Z.Sym.Loc.PS
