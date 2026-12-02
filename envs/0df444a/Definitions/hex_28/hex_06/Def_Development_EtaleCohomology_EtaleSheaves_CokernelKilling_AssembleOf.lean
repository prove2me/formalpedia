-- Prove2me | Definitions.hex_28.hex_06.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_AssembleOf
-- name    : Development_EtaleCohomology_EtaleSheaves_CokernelKilling_AssembleOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T15:55:26.268376+00:00
-- url     : https://prove2.me/theorems/28067987-2f60-5be5-b173-d9fa7aa5a896
-- title:
--   Assemble Of
-- statement:
--   Definitions and structural lemmas for Assemble Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CokernelKilling/AssembleOf.lean

import Definitions.hex_b0.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling
import Definitions.hex_33.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_FiniteSubcover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut
namespace LateralTheory.E.KillCokPf.Asm
abbrev piMap {D : CommRingCat.{0}} {ι : Type} (D₁ : ι → CommRingCat.{0}) (e : ∀ k, D ⟶ D₁ k) :
    D ⟶ CommRingCat.of (∀ k, D₁ k) :=
  CommRingCat.ofHom (Pi.ringHom fun k => (e k).hom)
def ProdGlue : Prop := Coprod → ∀ (q : ℕ) [NeZero q] (i : ℤ) {D Y' : CommRingCat.{0}} (φ' : D ⟶ Y') (m : ℤ)
  (y : H (ZMod q) (sch.obj (Spec Y')) (tw q i) m) {ι : Type} [Fintype ι] (D₁ : ι → CommRingCat.{0}) (e : ∀ k, D ⟶ D₁ k),
  (∀ k, Et (e k)) →
  (∀ k, ∃ (Y₁ : CommRingCat.{0}) (u : Y' ⟶ Y₁) (φ₁ : D₁ k ⟶ Y₁), IsPushout φ' (e k) u φ₁ ∧
      pull _ (sch.map (Spec.map u)) (tw q i) m y ∈ Set.range (pull _ (sch.map (Spec.map φ₁)) (tw q i) m)) →
  Et (piMap D₁ e) ∧ ∃ (Y'' : CommRingCat.{0}) (u : Y' ⟶ Y'') (φ'' : CommRingCat.of (∀ k, D₁ k) ⟶ Y''),
    IsPushout φ' (piMap D₁ e) u φ'' ∧
    pull _ (sch.map (Spec.map u)) (tw q i) m y ∈ Set.range (pull _ (sch.map (Spec.map φ'')) (tw q i) m)
end LateralTheory.E.KillCokPf.Asm


