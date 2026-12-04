-- Prove2me | Definitions.hex_a4.hex_60.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOpenSubgroup
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOpenSubgroup
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:00:30.80133+00:00
-- url     : https://prove2.me/theorems/a4601d30-1dff-5e7c-94d1-32cc28a672b7
-- title:
--   Exists Open Subgroup
-- statement:
--   Definitions and structural lemmas for Exists Open Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ExistsOpenSubgroup.lean

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_38.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsLabOfOrder
import Definitions.hex_8d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LabelSettingTameGenerator
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PendOf.Model
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Polynomial Module GlobalTheory.WeilDeligne Formalism.CyclotomicNorms
section Local
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
def IsTm (χ : Ine (F := E) A →* ℂˣ) : Prop :=
  IsOpen {σ | χ σ = 1} ∧ ∀ σ : Ine (F := E) A, (σ : G E Ω) ∈ Wild E A → χ σ = 1
end Local
section Om
variable (D : D7)
end Om
section Ties
variable {D : D7} (T : GlobalTheory.RowTie.WDTie D.nd D.naut)
def LabAll (γ : Fin 2 → PlE D.host → GE D.nd) : Prop :=
  ∀ k : Fin 2, ∀ w ∈ placesOver D.host.E (D.host.g k), ∀ a : D.naut.LP w,
    haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    D.naut.items₂ k w a = WD.lab (D.ntypes.teichC k) (γ k w) (T.e w a)
end Ties
section Rec
open GlobalTheory.RowTie.Model GlobalTheory.HeightCounting
def noBC {R : Ranks} {H : Formalism.BasicNotions.Host R} {what₂ : Rows.Data R} {N : NData R H what₂} (hE : IsEmpty N.Loc) (A : NAut N) :
    NBC A where
  AU := fun _ => PEmpty
  multAU := fun _ a => a.elim
  sphAU := fun _ a => a.elim
  locAU := fun _ a => a.elim
  satAU := fun _ a => a.elim
  satAU_card := fun _ a => a.elim
  Wt := fun _ => PEmpty
  infW := fun _ a => a.elim
  infW_card := fun _ a => a.elim
  wtAU := fun _ a => a.elim
  infW_alg := fun _ a => a.elim
  embAV := fun i => hE.elim i
  embAV_inj := fun i => hE.elim i
  embAV_loc := fun i => hE.elim i
  embAV_sat := fun i => hE.elim i
  embAV_sph := fun i => hE.elim i
  embAV_inf := fun i => hE.elim i
end Rec
section Forms
open TensorProduct
variable {D : D7}
def io (i : D.nd.Loc) : KK D.nd i →+* ℂ := (D.naut.iotaQC i).toRingHom.comp (D.naut.iotaQ i)
def omOf (P : PairedCharacterCondition.Pend D) : TameOm D :=
  ⟨P.om, P.om_one, P.om_mul, P.tameInertiaChar_mul_root, P.om_wild, P.om_open, P.om_inj, P.om_tg⟩
def cenOf (P : PairedCharacterCondition.Pend D) : CenO D := ⟨P.zO, P.zO_comm, P.zO_act⟩
end Forms
end GlobalTheory.PendOf.Model
end


