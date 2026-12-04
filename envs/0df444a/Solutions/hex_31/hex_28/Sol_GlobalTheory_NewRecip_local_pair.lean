-- Prove2me | solution 1 for GlobalTheory.NewRecip.local_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:05:02.302481+00:00
-- url     : https://prove2.me/submissions/2a3147a8-f5af-4d2f-88fe-2c7d2896dcc6

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_f8.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleUnramifiedOutsideVanishOnKernel
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedRepresentationKillsSmallSubgroupStatement
import Definitions.hex_92.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PairingEquivariantStatement
import Definitions.hex_71.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumInvEqZeroOfUnramifiedCocyclePowStatement
import Definitions.hex_73.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameCupProductInvariantUnramifiedHomStatement
import Definitions.hex_24.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReciprocityRelaxedSelmerDualSelmerNewPlace
import Theorems.hex_bb.hex_ee.Thm_GlobalTheory_NewRecip_conj_root
import Theorems.hex_c7.hex_f9.Thm_GlobalTheory_NewRecip_continuous_cConj
import Theorems.hex_41.hex_be.Thm_Formalism_FrobeniusOrbits_Discr_conj_root
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_43.hex_6f.Thm_Formalism_FrobeniusOrbits_RealCyclotomicSubfield_conj_root
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e6.hex_b5.Thm_GlobalTheory_AntiRamConj_mem_moveVal
import Theorems.hex_19.hex_3b.Thm_GlobalTheory_T_tame_cupProduct_invariant_unramified_hom
import Theorems.hex_c6.hex_9e.Thm_GlobalTheory_TwistDet_cConj_apply
import Theorems.hex_c0.hex_75.Thm_GlobalTheory_TwistDet_cConj_mem_ine
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
  GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate GlobalTheory.AntiRamConj GlobalTheory.UnramCocycle
open GlobalTheory GlobalTheory.NewRecip
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} {i : X.Tw}
namespace GlobalTheory.NewRecip
theorem _root_.solution (hT : TameLocal) {n : ℕ} (hn : 0 < n) {R W W' : Type} [CommRing R] [AddCommGroup W] [Module R W]
    [TopologicalSpace W] [DiscreteTopology W] [AddCommGroup W'] [Module R W'] [TopologicalSpace W'] [DiscreteTopology W']
    {ρ : Representation R (GE N) W} {ρ' : Representation R (GE N) W'} {B : W →+ W' →+ ZMod (X.l i ^ n)}
    (hc : ContAction ρ')
    (hB : ∀ g x y, B (ρ g x) (ρ' g y) =
      ((cycMod D.host.E N.Om (X.l i) n g : (ZMod (X.l i ^ n))ˣ) : ZMod (X.l i ^ n)) * B x y)
    (hW : ∀ m : W', X.l i ^ n • m = 0)
    {ζ : N.Om} (hζ : IsPrimitiveRoot ζ (X.l i ^ n)) {inv : InvFam D.host.E N.Om (X.l i) n}
    (hinv : IsLocalInvariants ζ inv) {P : PlE D.host} (hl : P ∉ placesOver D.host.E (X.l i))
    (hq : normV P ≡ 1 [MOD X.l i ^ n])
    (hP : ∀ g ∈ DecV N P, (∀ m, ρ g m = m) ∧ (∀ m, ρ' g m = m) ∧ cycMod D.host.E N.Om (X.l i) n g = 1)
    (hP' : ∀ g ∈ DecV N P, (∀ m, ρ (cConj X g) m = m) ∧ (∀ m, ρ' (cConj X g) m = m) ∧
      cycMod D.host.E N.Om (X.l i) n (cConj X g) = 1) {M : ℕ} (hM : 1 ≤ M)
    (d : GE N →* Multiplicative (ZMod (X.l i ^ M))) (hd : IsOpen (d.ker : Set (GE N))) {γ φ : GE N}
    (hγ : γ ∈ Ine (F := D.host.E) (N.plOm.1 P)) (hdγ : d γ = Multiplicative.ofAdd 1)
    (hφ : IsFrob (N.plOm.1 P) (normV P) φ) :
    ∃ u : (ZMod (X.l i ^ n))ˣ, ∀ (x : Z1 ρ) (y : Z1 ρ'),
      (∀ σ ∈ Ine (F := D.host.E) (N.plOm.1 P), y.1 σ = 0) →
      (∀ σ ∈ Ine (F := D.host.E) (moveVal X.cc (N.plOm.1 P)), y.1 σ = 0) →
      inv _ (Submodule.Quotient.mk (locZ (N.plOm.1 P) (cupZ hc hB x y))) = (u : ZMod (X.l i ^ n)) * B (x.1 γ) (y.1 φ) ∧
      inv _ (Submodule.Quotient.mk (locZ (moveVal X.cc (N.plOm.1 P)) (cupZ hc hB x y))) =
        -((u : ZMod (X.l i ^ n)) * B (x.1 (cConj X γ)) (y.1 (cConj X φ))) := by
  have hA := N.plOm.2 P
  obtain ⟨u, hu⟩ := GlobalTheory.T.tame_cupProduct_invariant_unramified_hom hT D.host.E N.Om (X.l i) n _ P hn hA hl hq (inv _) (hinv.1 _ _ hA).1 M hM d hd
    ⟨γ, Ine_le_Dec _ hγ⟩ ⟨φ, hφ.1⟩ hγ hdγ hφ
  refine ⟨u, fun x y hy hy' => ?_⟩
  have hμ : ∀ (g : DecV N P) m, muLoc D.host.E (X.l i) n (N.plOm.1 P) g m = m := fun g m => by
    change ((cycMod D.host.E N.Om (X.l i) n g : (ZMod (X.l i ^ n))ˣ) : ZMod (X.l i ^ n)) * m = m
    rw [(hP g g.2).2.2, Units.val_one, one_mul]
  have key := hu W W' B
  constructor
  · exact key (fun g => x.1 g) (fun g => y.1 g) hW (x.2.1.comp continuous_subtype_val) (y.2.1.comp continuous_subtype_val)
      (fun g h => by rw [Subgroup.coe_mul, x.2.2, (hP g g.2).1])
      (fun g h => by rw [Subgroup.coe_mul, y.2.2, (hP g g.2).2.1])
      (fun g hg => hy g hg) _ (fun g h => by
        change B (x.1 g) (ρ' g (y.1 h)) = B (x.1 g) (y.1 h)
        rw [(hP g g.2).2.1])
  · have hcc : Continuous ((cConj X).comp (DecV N P).subtype) := continuous_cConj.comp continuous_subtype_val
    let w : Z2 (muLoc D.host.E (X.l i) n (N.plOm.1 P)) :=
      compatiblePairCocycles2 (muRep D.host.E N.Om (X.l i) n) _ ((cConj X).comp (DecV N P).subtype) hcc LinearMap.id continuous_id
        (fun g m => by
          rw [hμ]
          change ((cycMod D.host.E N.Om (X.l i) n (cConj X g) : (ZMod (X.l i ^ n))ˣ) : ZMod (X.l i ^ n)) * m = m
          rw [(hP' g g.2).2.2, Units.val_one, one_mul]) (cupZ hc hB x y)
    have h1 := key (fun g => x.1 (cConj X g)) (fun g => y.1 (cConj X g)) hW (x.2.1.comp hcc) (y.2.1.comp hcc)
      (fun g h => by rw [Subgroup.coe_mul, map_mul, x.2.2, (hP' g g.2).1])
      (fun g h => by rw [Subgroup.coe_mul, map_mul, y.2.2, (hP' g g.2).2.1])
      (fun g hg => hy' _ (cConj_mem_ine X hg)) w (fun g h => by
        change B (x.1 (cConj X g)) (ρ' (cConj X g) (y.1 (cConj X h))) = B (x.1 (cConj X g)) (y.1 (cConj X h))
        rw [(hP' g g.2).2.1])
    have h2 := hinv.2 X.cc D.host.conj.toRingEquiv (cc_algebraMap X) (-1) (conj_root X.cc_cm hζ) _
      (moveVal X.cc (N.plOm.1 P)) P hA (fun x => by rw [mem_moveVal, RingEquiv.symm_apply_apply]) (-w)
      (locZ _ (cupZ hc hB x y)) (fun g h g' h' hg hh => by
        have e : ∀ {a b : GE N}, (∀ x, b (X.cc x) = X.cc (a x)) → b = cConj X a := fun hab => by
          ext x
          rw [cConj_apply, ← hab, RingEquiv.apply_symm_apply]
        change (cupZ hc hB x y).1 (g', h') = -1 * -(cupZ hc hB x y).1 (cConj X g, cConj X h)
        rw [e hg, e hh, neg_one_mul, neg_neg])
    rw [h2, Submodule.Quotient.mk_neg, map_neg, h1]
end GlobalTheory.NewRecip
