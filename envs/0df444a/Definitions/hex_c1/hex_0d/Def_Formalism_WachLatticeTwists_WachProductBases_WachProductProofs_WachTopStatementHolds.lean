-- Prove2me | Definitions.hex_c1.hex_0d.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_WachTopStatementHolds
-- name    : Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_WachTopStatementHolds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T19:40:19.74949+00:00
-- url     : https://prove2.me/theorems/c10d0223-6b6a-4131-aad8-3b51a07af47b
-- title:
--   Wach Top Statement Holds
-- statement:
--   Definitions and structural lemmas for Wach Top Statement Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/WachProductBases/WachProductProofs/WachTopStatementHolds.lean

import Definitions.hex_12.hex_e5.Def_Formalism_WachLatticeTwists_WachProductBases_StatementTop
import Definitions.hex_ff.hex_d8.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent
import Definitions.hex_9a.hex_89.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_AffineLineLocalAcyclicityOfStrictHenselianPoints
import Definitions.hex_51.hex_4b.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_ToWachModuleHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.N1
open Formalism.CoboundaryTransfers Finset
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A]
def NHom.killIdeal {S : HidaSetting O A} {ι : Type} {pr : Equiv.Perm ι} {D₁ D₂ : Type}
    [AddCommGroup D₁] [Module A D₁] [Module O D₁] [IsScalarTower O A D₁]
    [AddCommGroup D₂] [Module A D₂] [Module O D₂] [IsScalarTower O A D₂]
    {W₁ : NData S ι pr D₁} {W₂ : NData S ι pr D₂} (F : NHom W₁ W₂) (i : ι) : Ideal A where
  carrier := {a | F.Kills i a}
  add_mem' := by
    intro a b ha hb n hn
    obtain ⟨x, hx, hfx⟩ := ha n hn
    obtain ⟨y, hy, hfy⟩ := hb n hn
    exact ⟨x + y, (W₁.N i).add_mem hx hy, by rw [map_add, hfx, hfy, add_smul]⟩
  zero_mem' := fun n _ => ⟨0, (W₁.N i).zero_mem, by simp⟩
  smul_mem' := by
    intro r a ha n hn
    obtain ⟨x, hx, hfx⟩ := ha n hn
    exact ⟨r • x, (W₁.N i).smul_mem r hx, by rw [map_smul, hfx, smul_smul, smul_eq_mul]⟩
end Formalism.RepresentationBoundsCohomology.N1


