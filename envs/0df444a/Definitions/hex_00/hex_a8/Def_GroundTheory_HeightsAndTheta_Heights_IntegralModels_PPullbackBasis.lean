-- Prove2me | Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
-- name    : GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T09:45:07.797618+00:00
-- url     : https://prove2.me/theorems/00a80c47-08e8-5371-9d3e-716cf732f7d7
-- title:
--   PPullback Basis
-- statement:
--   Definitions and structural lemmas for PPullback Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean

import Mathlib
import Definitions.hex_6e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PullbackBasis
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Theorems.hex_06.hex_4f.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_bijective
import Theorems.hex_bb.hex_85.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp
import Theorems.hex_f9.hex_39.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp_hom
import Theorems.hex_bf.hex_34.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
noncomputable section
universe u
namespace PullbackBasis
variable {X : Scheme.{u}}
def unitFn (V : X.Opens) (r : Γ(X, V)) : Γ(structureModule X, V) := r
def sectionOf (N : X.Modules) {W : X.Opens} (hW : ⊤ ≤ W) (t : Γ(N, W)) : N.val.sections :=
  ⟨fun j => (N.presheaf.map (homOfLE (le_top.trans hW : j.unop ≤ W)).op).hom t,
    fun {j j'} g => by
      change (N.presheaf.map g).hom ((N.presheaf.map (homOfLE _).op).hom t) =
        (N.presheaf.map (homOfLE _).op).hom t
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl⟩
def homOfSection (N : X.Modules) {W : X.Opens} (hW : ⊤ ≤ W) (t : Γ(N, W)) :
    structureModule X ⟶ N :=
  (SheafOfModules.unitHomEquiv N).symm (sectionOf N hW t)
variable (X) in

abbrev freeRank (n : ℕ) : X.Modules := ⨁ fun _ : Fin n => structureModule X
def basisHom (N : X.Modules) {W : X.Opens} (hW : ⊤ ≤ W) {n : ℕ} (t : Fin n → Γ(N, W)) :
    freeRank X n ⟶ N :=
  biproduct.desc fun i => homOfSection N hW (t i)
def freeSec {n : ℕ} (V : X.Opens) (r : Fin n → Γ(X, V)) : Γ(freeRank X n, V) :=
  ∑ i, (biproduct.ι (fun _ : Fin n => structureModule X) i).app V (unitFn V (r i))
def freeCoord {n : ℕ} (V : X.Opens) (m : Γ(freeRank X n, V)) (j : Fin n) : Γ(X, V) :=
  (biproduct.π (fun _ : Fin n => structureModule X) j).app V m
section Pull
variable {T Z : Scheme.{u}}
open GroundTheory.Arith.Etale (pullbackUnitApp pullbackUnitApp_res pullbackUnitApp_comp
  pullbackUnitApp_comp_hom pullbackUnitApp_bijective)
end Pull
section Pull
variable {S T Y Z : Scheme.{u}}
open GroundTheory.Arith.Etale (pullbackUnitApp pullbackUnitApp_res pullbackUnitApp_comp
  pullbackUnitApp_comp_hom pullbackUnitApp_bijective)
end Pull
end PullbackBasis
end
end GroundTheory.Heights₂.Heights.Model


