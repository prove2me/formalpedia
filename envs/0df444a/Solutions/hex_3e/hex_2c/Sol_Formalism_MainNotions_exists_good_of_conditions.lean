-- Prove2me | solution 1 for Formalism.MainNotions.exists_good_of_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:13:30.594881+00:00
-- url     : https://prove2.me/submissions/0833c24a-8750-4daa-b245-0a30b386a246

import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Theorems.hex_1b.hex_02.Thm_Formalism_MainNotions_twEps_pos
import Theorems.hex_29.hex_8b.Thm_Formalism_MainNotions_psiAt_psiAt
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open NumberField Formalism.BasicNotions
open Classical
namespace Formalism.MainNotions
theorem _root_.solution (D : D7) (I : TwIn D) (twI : D.what₂.places.Pl → D.ntw.Tw)
    (sd : D.what₂.places.Pl → Bool) (hconds : IntegralHeckeForms.aux₃ D (BlochKatoReduction.bk0 D) I.E I.N0)
    (hset : ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → BlochKatoReduction.Gen.SetHyp (BlochKatoReduction.bk0 D) (twI w))
    (hI : ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → I.Ok (twI w))
    (hW1 : ∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → D.ntw.NonzeroIndexPlace (twI w)) :
    ∃ (Q : D.what₂.places.Pl → Finset (PlE D.host)) (k' : D.what₂.places.Pl → ℕ)
      (psi' : ∀ w, D.ntw.RCG (twI w) (Q w) →* (D.ntw.Ok (twI w) (k' w))ˣ),
      (∀ w, D.what₂.muAt w ≠ D.what₂.mu0 → TwGoodOne D I (twI w) (sd w) (Q w) (k' w) (psi' w)) ∧
      ∀ w w', twI w' = twI w →
        twPack D (twI w') (sd w') (Q w') (k' w') (psi' w') = twPack D (twI w) (sd w) (Q w) (k' w) (psi' w) := by
  have hne : ∀ i, Nonempty (Σ (Q : Finset (PlE D.host)) (k' : ℕ), D.ntw.RCG i Q →* (D.ntw.Ok i k')ˣ) :=
    fun i => ⟨⟨∅, 0, 1⟩⟩
  let good : ∀ i, (Σ (Q : Finset (PlE D.host)) (k' : ℕ), D.ntw.RCG i Q →* (D.ntw.Ok i k')ˣ) → Prop :=
    fun i s => IntegralHeckeForms.GoodTw D.nexp (BlochKatoReduction.bk0 D) I.E I.N0 i (twEps D i) (I.S i) (AvRec D) s.1 s.2.1 s.2.2
  let pk : ∀ i, Σ (Q : Finset (PlE D.host)) (k' : ℕ), D.ntw.RCG i Q →* (D.ntw.Ok i k')ˣ :=
    fun i => @Classical.epsilon _ (hne i) (good i)
  have hpk : ∀ i, (∃ s, good i s) → good i (pk i) := fun i h => Classical.epsilon_spec h
  refine ⟨fun w => (pk (twI w)).1, fun w => (pk (twI w)).2.1,
    fun w => BlochKatoReduction.Gen.psiAt (sd w) (pk (twI w)).2.2, ?_, ?_⟩
  · intro w hw
    have hP : ∃ s, good (twI w) s := by
      obtain ⟨Q, k', ψ, hg⟩ := hconds (twI w) (hW1 w hw) (hset w hw) (twEps D (twI w)) (twEps_pos D (twI w))
        (hI w hw).1 (I.S (twI w)) (hI w hw).2 (AvRec D)
      exact ⟨⟨Q, k', ψ⟩, hg⟩
    unfold TwGoodOne
    rw [psiAt_psiAt]
    exact hpk _ hP
  · intro w w' h
    unfold twPack
    rw [psiAt_psiAt, psiAt_psiAt]
    show (⟨twI w', pk (twI w')⟩ : TwPack D) = ⟨twI w, pk (twI w)⟩
    rw [h]
end Formalism.MainNotions
