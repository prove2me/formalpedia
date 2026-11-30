-- Prove2me | Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T22:44:42.169433+00:00
-- url     : https://prove2.me/theorems/78f735e0-5b04-527e-81e4-3bde507c858c
-- title:
--   Formal Series Conditions B1 To B4
-- statement:
--   Definitions and structural lemmas for Formal Series Conditions B1 To B4, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/FormalSeriesConditionsB1ToB4.lean

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_bb.hex_d7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_StandardPathBasisAnyRing
import Definitions.hex_f9.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleWordBasis
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Theorems.hex_8f.hex_29.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A3ev_domLe_eq
import Theorems.hex_8d.hex_48.Thm_Formalism_MainNotions_G_ColumnFamilies_dominanceOrder_iff
import Theorems.hex_76.hex_c7.Thm_Formalism_MainNotions_G_ColumnFamilies_standardPath_basis_any_ring
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_73.hex_e2.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_condition_from_integral_form
import Theorems.hex_71.hex_0b.Thm_Formalism_MainNotions_G_Joints_DecSys_comm_of_preserve
import Theorems.hex_79.hex_7b.Thm_Formalism_MainNotions_G_Joints_isGLRep_glOps
import Theorems.hex_c7.hex_d7.Thm_Formalism_MainNotions_G_Joints_isoDecomp
import Theorems.hex_66.hex_fb.Thm_Formalism_MainNotions_G_Joints_isoSub_map_of_comm
import Theorems.hex_1f.hex_52.Thm_Formalism_MainNotions_G_Joints_polProj_glAct
import Theorems.hex_f1.hex_db.Thm_Formalism_MainNotions_G_Joints_polProj_mem
import Theorems.hex_60.hex_42.Thm_Formalism_MainNotions_G_Joints_polProj_of_mem
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_73.hex_a3.Thm_Formalism_MainNotions_G_PolBridge_isoSub_eq_bot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
theorem dominance_trans {n : ℕ} {a b c : Fin n → ℤ} (h1 : DomLE a b) (h2 : DomLE b c) : DomLE a c :=
  ⟨fun x => (h1.1 x).trans (h2.1 x), h1.2.trans h2.2⟩
theorem dominance_refl {n : ℕ} (a : Fin n → ℤ) : DomLE a a := ⟨fun _ => le_rfl, rfl⟩
theorem dominance_antisymm {n : ℕ} {a b : Fin n → ℤ} (h1 : DomLE a b) (h2 : DomLE b a) : a = b := by
  have g1 := (dominanceOrder_iff a b).1 h1
  have g2 := (dominanceOrder_iff b a).1 h2
  exact Formalism.InvariantFactorPaths.GelfandTsetlinBases.A3ev.domLe_eq g2 (Finset.sum_le_sum fun j _ => g1.2 j)
abbrev WI (n N : ℕ) (LL : Letters (Fin N)) (B : Fin N → ℕ) :=
  {x : PPath n N LL B × (ℤ → Finset (Fin n)) // IsSt x.1.mu x.2}
section
variable (D : Formalism.BasicNotions.D7) {F : Type} [Field F] [CharZero F] {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)
include D in
theorem exists_isotypic_decomposition (S : Set (Fin N)) :
    ∃ e : (Fin n → ℤ) → Module.End F (MvPolynomial (Fin N × Fin n) F), DecSys (isoSub (glOps F n LL S)) e :=
  isoDecomp (glOps F n LL S) D (weight_condition_from_integral_form D) (isGLRep_glOps F (Fin N) LL n S)
include D in
theorem isotypic_eq_bot_of_not_dominant (S : Set (Fin N)) (a : Fin n → ℤ) (h : ¬ Dominant a) : isoSub (glOps F n LL S) a = ⊥ := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    exact absurd (fun x _ _ => x.elim0) h
  · have : NeZero n := ⟨by omega⟩
    exact Formalism.MainNotions.G.PolBridge.isoSub_eq_bot D (weight_condition_from_integral_form D) LL S a h
theorem isotypic_projector_stable (S : Set (Fin N)) {e : (Fin n → ℤ) → Module.End F (MvPolynomial (Fin N × Fin n) F)}
    (sys : DecSys (isoSub (glOps F n LL S)) e) (mu : Fin n → ℤ) (G : MvPolynomial (Fin N × Fin n) F)
    (hG : G ∈ Pol F n B) : e mu G ∈ Pol F n B := by
  have h := sys.comm_of_preserve (polProj F B)
    (fun nu => isoSub_map_of_comm (glOps F n LL S) (polProj F B) (fun a b x => polProj_glAct B LL S a b x) nu) mu G
  rw [polProj_of_mem B G hG] at h
  rw [← h]
  exact polProj_mem B _
def jointDecompositionData (h13 : TypeDecompositionsCommute D) (hN2 : LowerSetTypesSpan) :
    JointData F (MvPolynomial (Fin N × Fin n) F) (Fin (N + 1)) (fun _ => Fin n → ℤ) (WI n N LL B) where
  le := fun _ => DomLE
  dom := fun _ => Dominant
  le_refl := fun _ a => dominance_refl a
  le_trans := fun _ _ _ _ h1 h2 => dominance_trans h1 h2
  le_antisymm := fun _ _ _ h1 h2 => dominance_antisymm h1 h2
  W := fun i => isoSub (glOps F n LL {l | l.val < i.val})
  e := fun i => Classical.choose (exists_isotypic_decomposition D LL {l | l.val < i.val})
  sys := fun i => Classical.choose_spec (exists_isotypic_decomposition D LL {l | l.val < i.val})
  comm := fun i j a b => h13 F N n LL i j a b _ _
    ⟨(Classical.choose_spec (exists_isotypic_decomposition D LL {l | l.val < i.val})).id_on a,
      fun nu hne x hx => (Classical.choose_spec (exists_isotypic_decomposition D LL {l | l.val < i.val})).zero_on a nu hne x hx⟩
    ⟨(Classical.choose_spec (exists_isotypic_decomposition D LL {l | l.val < j.val})).id_on b,
      fun nu hne x hx => (Classical.choose_spec (exists_isotypic_decomposition D LL {l | l.val < j.val})).zero_on b nu hne x hx⟩
  bot := fun i a h => isotypic_eq_bot_of_not_dominant D LL _ a h
  Pl := Pol F n B
  stab := fun i a x hx => isotypic_projector_stable LL B _ (Classical.choose_spec (exists_isotypic_decomposition D LL {l | l.val < i.val})) a x hx
  b := fun x => Psi F x.1.1.mu x.1.2
  P := fun x i => x.1.1.mu i
  Pdom := fun x i => x.1.1.dom i
  li := (standardPath_basis_any_ring F N n LL B).1
  span := by
    rw [← (standardPath_basis_any_ring F N n LL B).2]
    congr 1
    ext G
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1.1, x.1.2, x.2, rfl⟩
    · rintro ⟨P, I, hI, rfl⟩
      exact ⟨⟨(P, I), hI⟩, rfl⟩
  low := fun i pi h1 h2 => by
    rw [hN2 F N n LL B i pi ⟨h1, h2⟩]
    congr 1
    ext G
    constructor
    · rintro ⟨P, I, hI, hp, rfl⟩
      exact ⟨⟨(P, I), hI⟩, hp, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1.1, x.1.2, x.2, hx, rfl⟩
end
end Formalism.MainNotions.G.ColumnFamilies


