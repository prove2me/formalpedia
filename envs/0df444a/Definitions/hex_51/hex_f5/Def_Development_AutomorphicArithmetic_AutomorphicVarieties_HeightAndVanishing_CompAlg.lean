-- Prove2me | Definitions.hex_51.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompAlg
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompAlg
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T13:30:30.304336+00:00
-- url     : https://prove2.me/theorems/51f5552c-5c22-58cd-b6ee-a1984770fc12
-- title:
--   Comp Alg
-- statement:
--   Definitions and structural lemmas for Comp Alg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/CompAlg.lean

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_ad.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ProjFacts
import Definitions.hex_ae.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ProjProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
theorem comp_unit {O : Type} [CommRing O] {N : ℕ} (r : ℕ) (χ : DirichletCharacter O N) (u : (ZMod N)ˣ) :
    (comp r χ).toUnitHom u = χ.toUnitHom (proj r N u) := by
  apply Units.ext
  rw [MulChar.coe_toUnitHom, comp, MulChar.ofUnitHom_coe, MonoidHom.comp_apply]
theorem comp_coe {O : Type} [CommRing O] {N : ℕ} (r : ℕ) (χ : DirichletCharacter O N) (u : (ZMod N)ˣ) :
    comp r χ (u : ZMod N) = χ (proj r N u : (ZMod N)ˣ) := by
  rw [← MulChar.coe_toUnitHom, comp_unit, MulChar.coe_toUnitHom]
noncomputable def compHom (O : Type) [CommRing O] (N : ℕ) (r : ℕ) :
    DirichletCharacter O N →* DirichletCharacter O N :=
  MonoidHom.mk' (comp r) fun χ χ' => by
    refine MulChar.ext fun u => ?_
    rw [MulChar.coeToFun_mul, Pi.mul_apply, comp_coe, comp_coe, comp_coe, MulChar.coeToFun_mul, Pi.mul_apply]
noncomputable def evalHom (O : Type) [CommRing O] (N : ℕ) (u : (ZMod N)ˣ) :
    DirichletCharacter O N →* O where
  toFun χ := χ (u : ZMod N)
  map_one' := MulChar.one_apply_coe u
  map_mul' χ χ' := by rw [MulChar.coeToFun_mul, Pi.mul_apply]


