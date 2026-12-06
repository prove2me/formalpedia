-- Prove2me | solution 1 for GlobalTheory.OneMapRefCompare.firstRow_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:02:36.144775+00:00
-- url     : https://prove2.me/submissions/424cf202-c2f8-459f-8b3f-7535679a0cc0

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_81.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_RationalLaws_RationalAdjointLaw
import Definitions.hex_d4.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConstOfConstOnDictLat
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivAtRecordOfEquivRow
import Definitions.hex_87.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGroupActsByLiftTranslationPrincipalType
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstRelIffTwistFactorAt
import Definitions.hex_e9.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoeffRoots
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_ca.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCovPinNotIsXiDet
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_ExistsCovPinIff
import Definitions.hex_01.hex_f3.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OfBeforeProjector
import Definitions.hex_3f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneMapTypingsEquiv
import Theorems.hex_37.hex_4f.Thm_GlobalTheory_FieldBC_actLev_and_actBC
import Theorems.hex_7b.hex_ca.Thm_GlobalTheory_FieldBC_secBC_and_cuspBC
import Theorems.hex_1d.hex_0a.Thm_GlobalTheory_OneMapRefCompare_cover_const
import Theorems.hex_33.hex_cf.Thm_GlobalTheory_OneMapRefCompare_equivAt_iff
import Theorems.hex_65.hex_a6.Thm_GlobalTheory_OneMapRefCompare_identity_iff
import Theorems.hex_7e.hex_0e.Thm_GlobalTheory_OneMapRefCompare_nonempty_data
import Theorems.hex_0a.hex_ba.Thm_GlobalTheory_OneMapRefCompare_norm_of_root
import Theorems.hex_5b.hex_f2.Thm_GlobalTheory_OneMapRefCompare_phRat_of_rationalLaw
import Theorems.hex_f7.hex_5b.Thm_GlobalTheory_OneMapRefCompare_pins_of_secondPins
import Theorems.hex_44.hex_63.Thm_GlobalTheory_OneMapRefCompare_rationalLaw_iff
import Theorems.hex_82.hex_6a.Thm_GlobalTheory_OneMapRefCompare_rationalLaw_mul
import Theorems.hex_bc.hex_c2.Thm_GlobalTheory_OneMapRefCompare_secondAt_firstOf
import Theorems.hex_5a.hex_45.Thm_GlobalTheory_OneMapRefCompare_secondPins_of_pins
import Theorems.hex_4a.hex_f6.Thm_GlobalTheory_PhaseRational_lift_rational
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000

section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace GlobalTheory.OneMapRefCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeDeterminantCharacters
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Rows
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {i : Fin D.R.m}
  (O : OMDat T.toCore R i Unit fun _ => A.μ0) (κ : WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : (R.MW i (sg0 D A)).Vec)
  (h : O.Cl' () → GA D (Vc D i))
set_option maxHeartbeats 1000000
theorem row_iff {F : Face D A} (hT : LawsJ T) (hC : R.Char F) (hn : κ.n = D.R.nV)
    (hF : O.c'.F = D.what₂.embLL.toRatAlgHom.fieldRange) (hP : O.Pins κ v₀ (iotaW T i) (T.x₀ ((i : ℕ) + 1) O.s0))
    (hR : Reads O v₀ h) : (∃ cc ph, O.OneMapOf κ v₀ cc ph) ↔ SecondAt O κ v₀ h := by
  obtain ⟨u, ⟨m, hm, hu⟩, hd⟩ := cover_const O κ v₀ hT hC.lev hP
  have hu0 : u ≠ 0 := fun e => by rw [e, zero_pow hm.ne'] at hu; exact zero_ne_one hu
  have hu1 : ‖(u : ℂ)‖ = 1 := norm_of_root ⟨m, hm, (map_pow (inC O.c') u m).symm.trans (by rw [hu, map_one])⟩
  have hu2 : (u : ℂ) ≠ 0 := fun e => hu0 (Subtype.ext e)
  obtain ⟨b, hb⟩ : ∃ b, D.what₂.embLL b = (u : ℂ) := hF.le u.2
  have hrk : κ.n = (Vc D i).rank := hn.trans (D.sp.V_rank _ (Nat.le_add_left _ _) i.2).symm
  have hE := fun cc => equivAt_iff O κ cc hT.toLawsM hP.act.1
  have hI := fun cc => identity_iff O κ v₀ cc h hT.toLawsM hP.act.2 hC.thP.thF_mem hrk hR.1 hR.2 hu0 hd
  constructor
  · rintro ⟨cc, ph, h1, ⟨-, -, -, h2⟩, -⟩
    obtain ⟨c1, c2, z, hz, ze, ⟨b', hb'⟩, hze, h3⟩ := (hI cc ph).1 h2
    have h4 := (rationalLaw_iff O κ v₀ cc ph).2 fun x =>
      GlobalTheory.PhaseRational.lift_rational O κ v₀ cc ph hF hP hT.toLawsM hn hC.thP.thF_mem h1 h2 () A.μ0 rfl x
    refine ⟨cc, (ze * u)⁻¹ * ph, z, c1, ?_, hz, (hE cc).1 h1, h3, ?_⟩
    · rw [norm_mul, norm_inv, norm_mul, norm_of_root hze, hu1, c2]; simp
    · have := rationalLaw_mul O κ v₀ cc (b' * b)⁻¹ h4
      rwa [map_inv₀, map_mul, hb, show D.what₂.embLL b' = ze from hb'] at this
  · rintro ⟨cc, ph, z, c1, c2, hz, h1, h2, h3⟩
    have h4 := (hE cc).2 h1
    refine ⟨cc, u * ph, h4, ⟨hF.ge, (GlobalTheory.FieldBC.secBC_and_cuspBC _ _ _ _ _ _ _ O.hle).2 _ _,
      (GlobalTheory.FieldBC.actLev_and_actBC _ _ _ _ _ _ _ O.hle _ _ hP.act.1).2, (hI cc _).2
        ⟨c1, by rw [norm_mul, hu1, c2, one_mul], z, hz, 1, one_mem _, ⟨1, one_pos, one_pow 1⟩, ?_⟩⟩, ?_⟩
    · rw [one_mul, inv_mul_cancel_left₀ hu2]
      exact h2
    · rw [← hb]
      exact phRat_of_rationalLaw O κ v₀ cc h4 hC.grp.chiW hC.thP.thG (rationalLaw_mul O κ v₀ cc b h3)
end Rows
end GlobalTheory.OneMapRefCompare
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.OneMapRefCompare
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
  Formalism.IndefR.Mult Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeDeterminantCharacters
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
  (i : Fin D.R.m)
set_option maxHeartbeats 1000000
theorem solution : FirstRow T R F κ v₀ i ↔ SecondRowField T R F κ v₀ i := by
  refine forall_congr' fun hC => forall_congr' fun ⟨fw⟩ => ?_
  have hn := (fw.kap i (D.eTau.symm 1)).2.2
  constructor
  · intro H c' hle hV jL lev c0' io dδ Cl _ h La Nc gam vol ep w hF h1 h2 h3
    classical
    obtain ⟨X, hR, hP⟩ := pins_of_secondPins hle hV jL lev c0' io dδ h La Nc gam vol ep w _ (κ i) fw.laws hC h1 h2 h3
    refine (secondAt_firstOf hle hV jL lev c0' io dδ h La Nc gam vol ep w _ (κ i) fw.laws.pins.2.1.2 h2.2.2 X).1
      ((row_iff _ (κ i) _ h fw.laws hC hn hF hP hR).1 ?_)
    have key : ∀ O : OMDat T.toCore R i Unit fun _ => A.μ0, O.c'.F = D.what₂.embLL.toRatAlgHom.fieldRange ∧
        O.Pins (κ i) (v₀ i (sg0 D A)) (iotaW T i) (T.x₀ ((i : ℕ) + 1) O.s0) →
          ∃ cc ph, O.OneMapOf (κ i) (v₀ i (sg0 D A)) cc ph := fun O => by
      have := H (Function.update (fun j => (nonempty_data T R fw.laws hle jL j).some) i O)
      unfold OMPins OneMapRow0 at this
      rwa [Function.update_self] at this
    exact key _ ⟨hF, hP⟩
  · intro H O hO
    obtain ⟨h, hR, h1, h2, h3⟩ := secondPins_of_pins (O i) (κ i) _ hO.2
    exact (row_iff (O i) (κ i) _ h fw.laws hC hn hO.1 hO.2 hR).2 (H _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ hO.1 h1 h2 h3)
