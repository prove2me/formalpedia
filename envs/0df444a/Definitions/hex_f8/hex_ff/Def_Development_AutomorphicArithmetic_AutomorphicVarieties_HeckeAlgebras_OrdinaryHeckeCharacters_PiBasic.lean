-- Prove2me | Definitions.hex_f8.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_PiBasic
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_PiBasic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T13:24:27.915816+00:00
-- url     : https://prove2.me/theorems/f8ff0f79-18ad-5b72-863e-6dd878e6d407
-- title:
--   Pi Basic
-- statement:
--   Definitions and structural lemmas for Pi Basic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/PiBasic.lean

import Definitions.hex_d2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CoefficientRepTrivialOnUnramified
import Definitions.hex_53.hex_37.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_GalUnitary
import Definitions.hex_b8.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdProj
import Definitions.hex_33.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_SpStab
import Definitions.hex_64.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_HiComm
import Definitions.hex_1d.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_SphComm
import Definitions.hex_53.hex_ff.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_LocIdem
import Definitions.hex_91.hex_ba.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PbMem
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section Helpers
open IsLocalRing Matrix UpperTheory.V.Hi
section Gen
variable {A M ι : Type} [CommRing A] [AddCommGroup M] [Module A M]
variable [IsLocalRing A]
end Gen
section Fr
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {A : Type} [CommRing A] {m : ℕ}
  (τ : X.Ub →* GL (Fin m) A) (θ : X.I.T →* Aˣ)
end Fr
section Grp
variable {B C : Type} [Group B] [Group C] (J : B →* C) (UQ : Subgroup C) (hc : ∀ u ∈ UQ, ∀ g, Commute u (J g))
include hc
end Grp
section Main
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {A : Type} [CommRing A] [IsCNL A] {m : ℕ}
  (τ : X.Ub →* GL (Fin m) A) (θ : X.I.T →* Aˣ)
end Main
section Top
variable {Q : Type} [Fintype Q] [DecidableEq Q] {G : Q → Type} [∀ q, Group (G q)] [∀ q, TopologicalSpace (G q)]
  [∀ q, IsTopologicalGroup (G q)]
end Top
end Helpers
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Polynomial ValuativeRel IsLocalRing GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V UpperTheory.V.Hi
open UpperTheory.V.HV (Coef)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option synthInstance.maxHeartbeats 200000


