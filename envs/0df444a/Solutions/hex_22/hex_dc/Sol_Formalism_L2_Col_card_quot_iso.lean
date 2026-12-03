-- Prove2me | solution 1 for Formalism.L2.Col.card_quot_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:05:19.624307+00:00
-- url     : https://prove2.me/submissions/119a55e9-1c2b-47c2-be3a-20559fe32459

import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c8.hex_08.Def_Formalism_LocalToGlobal_Columns_HeckeSpCount
import Theorems.hex_ee.hex_4e.Thm_Formalism_L2_Col_card_subspaces_cofinrank
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
namespace Formalism.L2.Col
theorem _root_.solution {R k V : Type} [CommRing R] [Field k] [Fintype k] [Algebra R k]
    (hs : Function.Surjective (algebraMap R k)) [AddCommGroup V] [Module R V] [Module k V]
    [IsScalarTower R k V] [Finite V] (i : ℕ) :
    Nat.card {W : Submodule R V // Nonempty ((V ⧸ W) ≃ₗ[R] (Fin i → k))} =
      gaussBin (Fintype.card k) (finrank k V) i := by
  classical
  haveI : FiniteDimensional k V := Module.Finite.of_finite
  have key : ∀ W' : Submodule k V,
      Nonempty ((V ⧸ W'.restrictScalars R) ≃ₗ[R] (Fin i → k)) ↔ finrank k (V ⧸ W') = i := by
    intro W'
    constructor
    · rintro ⟨f⟩
      let g := (Submodule.Quotient.restrictScalarsEquiv R W').symm.trans f
      let g' : (V ⧸ W') ≃ₗ[k] (Fin i → k) :=
        { g with
          map_smul' := fun c x => by
            obtain ⟨r, rfl⟩ := hs c
            show g (algebraMap R k r • x) = algebraMap R k r • g x
            rw [algebraMap_smul, algebraMap_smul, map_smul] }
      rw [g'.finrank_eq, Module.finrank_fin_fun]
    · intro h
      have e := LinearEquiv.ofFinrankEq (V ⧸ W') (Fin i → k) (by rw [h, Module.finrank_fin_fun])
      exact ⟨(Submodule.Quotient.restrictScalarsEquiv R W').trans (e.restrictScalars R)⟩
  let toK : Submodule R V → Submodule k V := fun W =>
    { carrier := W
      add_mem' := W.add_mem
      zero_mem' := W.zero_mem
      smul_mem' := fun c x hx => by
        obtain ⟨r, rfl⟩ := hs c
        rw [algebraMap_smul]
        exact W.smul_mem r hx }
  have hrs : ∀ W : Submodule R V, (toK W).restrictScalars R = W := fun W => Submodule.ext fun _ => Iff.rfl
  let e : {W : Submodule R V // Nonempty ((V ⧸ W) ≃ₗ[R] (Fin i → k))} ≃
      {W' : Submodule k V // finrank k (V ⧸ W') = i} :=
    { toFun := fun W => ⟨toK W.1, (key (toK W.1)).1 (by rw [hrs]; exact W.2)⟩
      invFun := fun W' => ⟨W'.1.restrictScalars R, (key W'.1).2 W'.2⟩
      left_inv := fun W => Subtype.ext (Submodule.ext fun _ => Iff.rfl)
      right_inv := fun W' => Subtype.ext (Submodule.ext fun _ => Iff.rfl) }
  rw [Nat.card_congr e, card_subspaces_cofinrank]
end Formalism.L2.Col
