-- Prove2me | Definitions.hex_ae.hex_d1.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_CompletionIntegersIff
-- name    : Formalism_LocalToGlobal_GroupLattices_LevelGatherings_CompletionIntegersIff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:57:19.826733+00:00
-- url     : https://prove2.me/theorems/aed1d4c1-5d92-5faf-94f4-78ed992b8586
-- title:
--   Completion Integers Iff
-- statement:
--   Definitions and structural lemmas for Completion Integers Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/CompletionIntegersIff.lean

import Definitions.hex_37.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_CastGLApply
import Definitions.hex_d3.hex_a3.Def_Formalism_LocalToGlobal_HermitianColumns_CompletionIntegersIff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ad.hex_83.Thm_Formalism_L2_G_castGL_apply
import Theorems.hex_c8.hex_8d.Thm_Formalism_L2_G_levC_act
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
namespace Formalism.L2.G
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
structure LocId (L : ColLevel R F E sp gp C A clsLat) (p nV : ℕ) (W Qq : Type) [CommRing W] [Field Qq] [Algebra W Qq] where
  pl : Fin nV ≃ {v : HeightOneSpectrum (𝓞 F) // ((p : ℕ) : 𝓞 F) ∈ v.asIdeal}
  eQ : ∀ v : Fin nV, Qq ≃+* (pl v).1.adicCompletion F
  completion_integers_iff : ∀ v (x : Qq), x ∈ Set.range (algebraMap W Qq) ↔ eQ v x ∈ (pl v).1.adicCompletionIntegers F
  spl : ∀ w : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∈ w.asIdeal →
    E ⊗[F] w.adicCompletion F ≃+* w.adicCompletion F × w.adicCompletion F
  spl_sig : ∀ w h x, spl w h (sigR sp.cm.sig (w.adicCompletion F) x) = swapR _ (spl w h x)
  spl_alg : ∀ w h (a : w.adicCompletion F), spl w h ((1 : E) ⊗ₜ[F] a) = (a, a)
  fr : ∀ w : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∈ w.asIdeal → GL (Fin R.k) (w.adicCompletion F)
  fr_lat : ∀ w h (t : Fin R.k → w.adicCompletion F),
    (∃ x ∈ Formalism.L2.Herm.locL w L.Lb, ∀ a, (spl w h (x a)).1 = t a) ↔
      ∀ a, (((fr w h)⁻¹ : GL (Fin R.k) (w.adicCompletion F)) :
        Matrix (Fin R.k) (Fin R.k) (w.adicCompletion F)).mulVec t a ∈ w.adicCompletionIntegers F
namespace LocId
variable {L : ColLevel R F E sp gp C A clsLat} {p nV : ℕ} {W Qq : Type} [CommRing W] [Field Qq] [Algebra W Qq]
  (I : LocId L p nV W Qq)
def iw (v : Fin nV) : E →+* Qq :=
  (I.eQ v).symm.toRingHom.comp ((RingHom.fst _ _).comp ((I.spl (I.pl v).1 (I.pl v).2).toRingHom.comp
    (inclE (F := F) ((I.pl v).1.adicCompletion F))))
def frQ (v : Fin nV) : GL (Fin R.k) Qq := bc (I.eQ v).symm.toRingHom (I.fr (I.pl v).1 (I.pl v).2)
end LocId
variable {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
  [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} {m : ℕ}
abbrev compL (L : ColLevel R F E sp gp C A clsLat) (p : ℕ) : Type :=
  compC sp.cm.sig sp.gram0 (Formalism.L2.Herm.awayFrom₂ L p)
abbrev gatOfLevel (L : ColLevel R F E sp gp C A clsLat) (hS : HidaSetting p n' W Qq O Kf ι σ j w) (nV r : ℕ)
    (lam0 : Fin nV → Fin n' → Fin (m + 1) → ℤ) (dom : ∀ v, IsDominant (lam0 v)) (hk : m + 1 = R.k)
    (I : LocId L p nV W Qq) (ψ : Formalism.L2.Herm.awayFrom₂ L p →* Oˣ)
    (y : compL L p → UPts sp.cm.sig sp.gram0 (Formalism.L2.Herm.Af F)) [Finite (compL L p)] (e : ℕ) : GAtP p :=
  gatConst sp.cm.sig sp.gram0 (Formalism.L2.Herm.awayFrom₂ L p) hS nV r lam0 dom hk I.iw I.frQ ψ (fun i => (y i : GL (Fin R.k) (E ⊗[F] Formalism.L2.Herm.Af F))) e
set_option maxHeartbeats 2000000 in

def gatOfLevel_tie (L : ColLevel R F E sp gp C A clsLat) (hS : HidaSetting p n' W Qq O Kf ι σ j w) (nV r : ℕ)
    (lam0 : Fin nV → Fin n' → Fin (m + 1) → ℤ) (dom : ∀ v, IsDominant (lam0 v)) (hk : m + 1 = R.k)
    (I : LocId L p nV W Qq) (ψ : Formalism.L2.Herm.awayFrom₂ L p →* Oˣ)
    (y : compL L p → UPts sp.cm.sig sp.gram0 (Formalism.L2.Herm.Af F)) [Finite (compL L p)] (e : ℕ)
    (hy : ∀ i, (Quotient.mk'' (y i) : compL L p) = i)
    (hyp : ∀ i (w' : HeightOneSpectrum (𝓞 F)), ((p : ℕ) : 𝓞 F) ∈ w'.asIdeal →
      bc (prV (E := E) w') (y i : GL (Fin R.k) (E ⊗[F] Formalism.L2.Herm.Af F)) = 1) :
    Formalism.L2.Herm.GLevTie L (gatOfLevel L hS nV r lam0 dom hk I ψ y e) where
  rk := hk
  pl := I.pl
  eQ := fun v w' h => h ▸ I.eQ v
  completion_integers_iff := by
    intro v w' h x
    subst h
    exact I.completion_integers_iff v x
  spl := I.spl
  spl_sig := I.spl_sig
  spl_alg := I.spl_alg
  fr := I.fr
  fr_lat := I.fr_lat
  yG := y
  yG_p := hyp
  yG_bij := ⟨fun a b hab => by
      have h1 := hy a; have h2 := hy b
      simp only at hab
      rw [← h1, ← h2]; exact hab, fun i => ⟨i, hy i⟩⟩
  gamI := fun i => (gamC sp.cm.sig sp.gram0 (Formalism.L2.Herm.awayFrom₂ L p) (y i : GL (Fin R.k) (E ⊗[F] Formalism.L2.Herm.Af F))).subtype
  gamI_inj := fun i => Subtype.val_injective
  gamI_range := by
    intro i γ
    constructor
    · rintro ⟨g, rfl⟩
      exact g.2
    · intro h
      exact ⟨⟨γ, h⟩, rfl⟩
  act_eq := by
    intro i v w' h hw γ a b a' b' ha hb
    subst h
    have h1 := levC_act sp.cm.sig sp.gram0 (Formalism.L2.Herm.awayFrom₂ L p) hS nV r lam0 dom hk I.iw I.frQ ψ
      (y i : GL (Fin R.k) (E ⊗[F] Formalism.L2.Herm.Af F)) v γ
    have h2 : (((gatOfLevel L hS nV r lam0 dom hk I ψ y e).lev i).act v γ : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) a b =
        (castGL hk Qq (((gatOfLevel L hS nV r lam0 dom hk I ψ y e).lev i).act v γ) :
          Matrix (Fin R.k) (Fin R.k) Qq) a' b' := by
      rw [castGL_apply]
      have ea : a = Fin.cast hk.symm a' := Fin.ext ha
      have eb : b = Fin.cast hk.symm b' := Fin.ext hb
      rw [ea, eb]
    have h3 : (I.frQ v)⁻¹ * bc (I.iw v) (gamMat sp.cm.sig sp.gram0 (Formalism.L2.Herm.awayFrom₂ L p)
          (y i : GL (Fin R.k) (E ⊗[F] Formalism.L2.Herm.Af F)) γ) * I.frQ v =
        bc (I.eQ v).symm.toRingHom ((I.fr (I.pl v).1 (I.pl v).2)⁻¹ *
          bc ((RingHom.fst _ _).comp (I.spl (I.pl v).1 (I.pl v).2).toRingHom)
            (bc (inclE (F := F) ((I.pl v).1.adicCompletion F)) (gamMat sp.cm.sig sp.gram0 (Formalism.L2.Herm.awayFrom₂ L p)
              (y i : GL (Fin R.k) (E ⊗[F] Formalism.L2.Herm.Af F)) γ)) * I.fr (I.pl v).1 (I.pl v).2) := by
      rw [map_mul, map_mul, map_inv]
      rfl
    show I.eQ v _ = _
    rw [h2, h1, h3]
    show I.eQ v ((I.eQ v).symm _) = _
    rw [RingEquiv.apply_symm_apply]
    rfl
end Formalism.L2.G


