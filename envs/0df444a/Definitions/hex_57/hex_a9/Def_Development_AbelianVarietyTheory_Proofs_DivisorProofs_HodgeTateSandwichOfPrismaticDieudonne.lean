-- Prove2me | Definitions.hex_57.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichOfPrismaticDieudonne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichOfPrismaticDieudonne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T09:05:40.831485+00:00
-- url     : https://prove2.me/theorems/57a953cd-5b5d-43be-928a-911ab2f99b87
-- title:
--   Hodge Tate Sandwich Of Prismatic Dieudonne
-- statement:
--   Definitions and structural lemmas for Hodge Tate Sandwich Of Prismatic Dieudonne, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateSandwichOfPrismaticDieudonne.lean

import Mathlib
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_57.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__InjectiveOfSmulMemRange_2dd4f395430d1cd0
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal Matrix CategoryTheory Function
namespace GlobalTheory.DieudonneSandwich
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
section Linear
end Linear
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]
theorem form_map_smul (M : PDivGroup p O ⥤ ModuleCat.{0} (Ainf p O)) [M.Additive]
    {G G' : PDivGroup p O} (l : M.obj G' →ₗ[Ainf p O] Ainf p O) (m : M.obj G) (a : ℤ_[p])
    (f : G ⟶ G') : l (M.map (a • f) m) = ofPadic p O a * l (M.map f m) := by
  haveI : IsAdicComplete (span {(p : Ainf p O)}) (Ainf p O) := WittVector.isAdicCompleteIdealSpanP
  let T : (G ⟶ G') →+ Ainf p O :=
    AddMonoidHom.mk' (fun f => l (M.map f m)) fun f g => by
      rw [M.map_add, ← map_add]; rfl
  exact Dieudonne.map_padic_smul (ofPadic p O) T a f
def tateToM (M : PDivGroup p O ⥤ ModuleCat.{0} (Ainf p O)) [M.Additive] {G : PDivGroup p O}
    {h : ℕ} (b : Module.Basis (Fin h) (Ainf p O) (M.obj G)) (m₀ : M.obj (const p O)) :
    G.Tate →ₛₗ[ofPadic p O] M.obj G where
  toFun t := M.map (constHom G t) m₀
  map_add' s t := by rw [map_add, M.map_add]; rfl
  map_smul' a t := b.ext_elem fun i => by
    rw [map_smul, map_smul]
    exact form_map_smul M (b.coord i) m₀ a _
def endMap (M : PDivGroup p O ⥤ ModuleCat.{0} (Ainf p O)) [M.Additive] (G : PDivGroup p O) :
    End G →+* Module.End (Ainf p O) (M.obj G) where
  toFun f := (M.map f).hom
  map_one' := congrArg ModuleCat.Hom.hom (M.map_id G)
  map_mul' f g := congrArg ModuleCat.Hom.hom (M.map_comp g f)
  map_zero' := congrArg ModuleCat.Hom.hom (M.map_zero G G)
  map_add' f g := congrArg ModuleCat.Hom.hom (M.map_add (f := f) (g := g))
end GlobalTheory.DieudonneSandwich


