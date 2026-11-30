-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.ArcF.tr_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:10:55.978127+00:00
-- url     : https://prove2.me/submissions/9bfcc36a-8065-4845-b31e-07cd23b18d8a

import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_17.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfMembership
import Theorems.hex_2d.hex_2c.Thm_Formalism_MainNotions_UnusedSlot80_ArcF_phiA_pow_comp
import Theorems.hex_49.hex_8e.Thm_Formalism_MainNotions_LiftingTheory_tr_trunc_int
import Theorems.hex_3e.hex_6c.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_arc_ring
import Theorems.hex_cc.hex_4f.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_sig_le
import Theorems.hex_e0.hex_21.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_pow_mem_A__f49f42c0b392


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ArcF
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.PhiPowers TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.UnusedSlot80.ArcF
theorem _root_.solution [IsDomain O] (hR : Formalism.MainNotions.LiftingTheory.UniformizerRingClause W) (hTr : Formalism.MainNotions.LiftingTheory.coreTr W)
    (hCA : Formalism.MainNotions.LiftingTheory.CaseA W) (h5p : 5 ≤ PD.p) (A : Formalism.MainNotions.ArcLiftingSetup.ArcP n) (hA : A.OK) (a : ZMod n)
    (e : ℕ) (hje : A.j ≤ e) (r : ℕ) :
    ∃ a₁ ∈ W.AΔ, ∃ a₂ ∈ W.AΔ, ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p * ((W.φA ^ e) W.π₀) ^ r =
      ((PD.p : ℕ) : LetA O n) ^ Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p r * a₁ +
        W.π₀ * Formalism.MainNotions.ArcLiftingSetup.abelian₂ W A a e ^ 2 * a₂ := by
  have hsgσ := Formalism.MainNotions.UnusedSlot80.Relay2.sig_le A PD.p
  obtain ⟨ta, hta, tB, htB, htr⟩ :=
    Formalism.MainNotions.LiftingTheory.tr_trunc_int W hR hCA.2.2 A.j (2 * A.G₀) (A.M PD.p) r hA.2.1
  obtain ⟨uu, huu, hJJ⟩ := Formalism.MainNotions.UnusedSlot80.ArcC.arc_ring W (hTr hCA).2.1 hR.1 h5p A hA a e hje
  have H := congrArg (W.φA ^ (e - A.j)) htr
  rw [map_mul, map_pow, map_natCast, phiA_pow_comp W e A.j hje, map_add, map_mul, map_mul, map_pow,
    map_natCast, hJJ] at H
  have hpA : ∀ t : ℕ, ((PD.p : ℕ) : LetA O n) ^ t ∈ W.AΔ := fun t => W.AΔ.pow_mem (W.AΔ.natCast_mem _) t
  refine ⟨((PD.p : ℕ) : LetA O n) ^ (A.σ PD.p - Formalism.NOK.sigNOK PD.p (2 * A.G₀) (A.M PD.p) A.j) *
      (W.φA ^ (e - A.j)) ta, W.AΔ.mul_mem (hpA _) (φA_pow_mem_AΔ W hta _),
    ((PD.p : ℕ) : LetA O n) ^ (A.σ PD.p - Formalism.NOK.sigNOK PD.p (2 * A.G₀) (A.M PD.p) A.j) * uu *
      (W.φA ^ (e - A.j)) tB, W.AΔ.mul_mem (W.AΔ.mul_mem (hpA _) huu) (φA_pow_mem_AΔ W htB _), ?_⟩
  have e1 : ((PD.p : ℕ) : LetA O n) ^ A.σ PD.p =
      ((PD.p : ℕ) : LetA O n) ^ (A.σ PD.p - Formalism.NOK.sigNOK PD.p (2 * A.G₀) (A.M PD.p) A.j) *
        ((PD.p : ℕ) : LetA O n) ^ Formalism.NOK.sigNOK PD.p (2 * A.G₀) (A.M PD.p) A.j := by
    rw [← pow_add, Nat.sub_add_cancel hsgσ]
  have hEx : Formalism.MainNotions.UnusedSlot80.Relay2.Ex PD.p r = ⌈(r : ℝ) * PD.p / ((PD.p : ℝ) - 1)⌉₊ := rfl
  rw [e1, hEx]
  linear_combination ((PD.p : ℕ) : LetA O n) ^ (A.σ PD.p - Formalism.NOK.sigNOK PD.p (2 * A.G₀) (A.M PD.p) A.j) * H
end Formalism.MainNotions.UnusedSlot80.ArcF
