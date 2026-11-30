-- Prove2me | Definitions.hex_85.hex_fb.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GFaceSnGCastSucc
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_GFaceSnGCastSucc
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:49:42.573136+00:00
-- url     : https://prove2.me/theorems/85fb3212-8808-5cc0-a70b-2c7e1942bd89
-- title:
--   GFace Sn GCast Succ
-- statement:
--   Definitions and structural lemmas for GFace Sn GCast Succ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/EtaleCohomology/GFaceSnGCastSucc.lean

import Definitions.hex_e5.hex_2f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_VanishOfExact
import Definitions.hex_83.hex_4c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FaceSnocCastSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.CH
open GlobalTheory.CatH (face toLast)
namespace UpperTheory.Ru.crystallineComparison.Th
variable {C : Type 1} [Category.{0} C]
variable {P : C ⥤ Type}
def snG {m : ℕ} {B : C} (g : Gen P m B) (z : P.obj B) (h : (P.map g.2) (g.1.obj (Fin.last m)).2 = z) : Gen P (m + 1) B :=
  ⟨snoc g.1 (X := (⟨B, z⟩ : P.Elements)) ⟨g.2, h⟩, (snε g.1 (X := (⟨B, z⟩ : P.Elements)) ⟨g.2, h⟩).1⟩
def sn {m : ℕ} {B : C} (g : Gen P m B) : Gen P (m + 1) B := snG g _ rfl
def hh (B : C) (m : ℕ) : (L P m).obj B →+ (L P (m + 1)).obj B := (FreeAbelianGroup.map sn : FreeAbelianGroup (Gen P m B) →+ _)
def ofL {k : ℕ} {B : C} (g : Gen P k B) : (L P k).obj B := FreeAbelianGroup.of g
end UpperTheory.Ru.crystallineComparison.Th


