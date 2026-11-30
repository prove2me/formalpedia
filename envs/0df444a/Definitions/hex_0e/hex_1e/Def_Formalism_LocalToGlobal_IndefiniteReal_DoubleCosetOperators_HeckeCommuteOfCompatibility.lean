-- Prove2me | Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
-- name    : Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:17:21.791655+00:00
-- url     : https://prove2.me/theorems/0e1e71f2-bbeb-543c-a558-a19f9a846e05
-- title:
--   Hecke Commute Of Compatibility
-- statement:
--   Definitions and structural lemmas for Hecke Commute Of Compatibility, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HeckeCommuteOfCompatibility.lean

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_b3.hex_9e.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_HeckeActMem
import Definitions.hex_09.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeVariant
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_aa.hex_af.Thm_Formalism_UG_Final_HeckeActMem
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_ad.hex_1b.Thm_Formalism_UG_Final_TjMem
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField IsDedekindDomain Formalism.UG
namespace Formalism.IndefR.NX
section Op
variable {G H : Type} [Group G] [Group H] {k : Type} [CommRing k] {W : Type} [AddCommGroup W] [Module k W]
def opAt (ι : H →* G) (KH : Subgroup H) (f : H → k) (φ : G → W) (g : G) : W :=
  ∑ᶠ x : H ⧸ KH, f x.out • φ (g * ι x.out)
def resAt (ι : H →* G) (φ : G → W) (g : G) : H → W := fun y => φ (g * ι y)
def RightInv (S : Set G) (φ : G → W) : Prop := ∀ g, ∀ s ∈ S, φ (g * s) = φ g
end Op
section Twist
variable {H : Type} [Group H] {k : Type} [CommRing k]
def twist (χ : H →* k) (f : H → k) : H → k := fun x => χ x * f x
theorem twist_mem {KH : Subgroup H} {χ : H →* k} (hχ : ∀ κ ∈ KH, χ κ = 1) {f : H → k} (hf : f ∈ Hecke k KH) :
    twist χ f ∈ Hecke k KH := by
  obtain ⟨hb, S, hS⟩ := hf
  refine ⟨fun a b g => ?_, S, fun g hg => hS g fun h0 => hg ?_⟩
  · simp only [twist, map_mul, hχ a a.2, hχ b b.2, one_mul, mul_one, hb a b g]
  · simp [twist, h0]
end Twist
section GLv
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
abbrev Kv : Subgroup (GL (Fin n) (v.adicCompletion F)) := GLint (Fin n) (Ov F v)
variable {v n} {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module ℂ W]
def hkN (ι : GL (Fin n) (v.adicCompletion F) →* G) (χ : GL (Fin n) (v.adicCompletion F) →* ℂ)
    (ϖ : v.adicCompletion F) (k : ℕ) (φ : G → W) : G → W :=
  opAt ι (Kv v n) (twist χ (Tj ℂ n (Ov F v) ϖ k)) φ
theorem hkN_fun_mem {χ : GL (Fin n) (v.adicCompletion F) →* ℂ} (hχ : ∀ κ ∈ Kv v n, χ κ = 1)
    {ϖ : v.adicCompletion F} (hϖ : ϖ ≠ 0) (k : ℕ) : twist χ (Tj ℂ n (Ov F v) ϖ k) ∈ Hecke ℂ (Kv v n) :=
  twist_mem hχ (Formalism.UG.Final.TjMem _ (Ov F v) ϖ ℂ n k hϖ)
end GLv
section Reps
variable {G H : Type} [Group G] [Group H] {k : Type} [CommRing k] {W : Type} [AddCommGroup W] [Module k W]
def IsDCSys (KH : Subgroup H) (α : H) (R : Finset H) : Prop :=
  (∀ γ ∈ R, γ ∈ DoubleCoset.doubleCoset α (KH : Set H) KH) ∧
  ∀ x ∈ DoubleCoset.doubleCoset α (KH : Set H) KH, ∃! γ, γ ∈ R ∧ γ⁻¹ * x ∈ KH
end Reps
section Concrete
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def compV (V : HSp D) (v : HeightOneSpectrum (𝓞 D.host.F)) (h : GA D V) :
    GL (Fin V.rank) (D.host.E ⊗[D.host.F] v.adicCompletion D.host.F) :=
  Formalism.UG.bc (Formalism.UG.prV (E := D.host.E) v) (Formalism.IndefR.Lev.finE V h)
structure SplitEmb (V : HSp D) (K : Set (GA D V)) where
  Sp : Set (HeightOneSpectrum (𝓞 D.host.F))
  sp : ∀ v ∈ Sp, D.host.E ⊗[D.host.F] v.adicCompletion D.host.F ≃+* v.adicCompletion D.host.F × v.adicCompletion D.host.F
  sp_sig : ∀ v (hv : v ∈ Sp) x, sp v hv (sigR D.sp.cm.sig (v.adicCompletion D.host.F) x) = swapR _ (sp v hv x)
  sp_alg : ∀ v (hv : v ∈ Sp) (a : v.adicCompletion D.host.F), sp v hv ((1 : D.host.E) ⊗ₜ[D.host.F] a) = (a, a)
  emb : ∀ v : HeightOneSpectrum (𝓞 D.host.F), GL (Fin V.rank) (v.adicCompletion D.host.F) →* GA D V
  emb_fin : ∀ v a, emb v a ∈ GfC V
  emb_at : ∀ v (hv : v ∈ Sp) a, Formalism.UG.bc ((RingHom.fst _ _).comp (sp v hv).toRingHom) (compV V v (emb v a)) = a
  emb_off : ∀ v ∈ Sp, ∀ a, ∀ w, w ≠ v → compV V w (emb v a) = 1
  emb_K : ∀ v, ∀ a ∈ Kv v V.rank, emb v a ∈ K
  emb_comm : ∀ v v', v ≠ v' → ∀ a b, emb v a * emb v' b = emb v' b * emb v a
def SplitEmb.triv (V : HSp D) (K : Set (GA D V)) (hK : (1 : GA D V) ∈ K) : SplitEmb V K where
  Sp := ∅
  sp _ hv := absurd hv (Set.notMem_empty _)
  sp_sig _ hv := absurd hv (Set.notMem_empty _)
  sp_alg _ hv := absurd hv (Set.notMem_empty _)
  emb _ := 1
  emb_fin _ _ := (GfC V).one_mem
  emb_at _ hv := absurd hv (Set.notMem_empty _)
  emb_off _ hv := absurd hv (Set.notMem_empty _)
  emb_K _ _ _ := hK
  emb_comm _ _ _ _ _ := by simp
def hkGA {V : HSp D} {K : Set (GA D V)} (S : SplitEmb V K) (v : HeightOneSpectrum (𝓞 D.host.F))
    (f : GL (Fin V.rank) (v.adicCompletion D.host.F) → ℂ) (φ : GA D V → ℂ) : GA D V → ℂ :=
  opAt (S.emb v) (Kv v V.rank) f φ
variable {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
def HkTie (Y : NExp D.R D.host D.what₂ D.LL0 N X) : Prop :=
  ∀ (i : X.Tw) (j : ℕ) (b : Bool), ∃ (V : HSp D) (K : Set (GA D V)) (S : SplitEmb V K)
    (ev : Y.Fm i j b →+ (GA D V → ℂ)) (vP : PlE D.host → HeightOneSpectrum (𝓞 D.host.F))
    (hf : ∀ (_ : ℕ) (P : PlE D.host), GL (Fin V.rank) ((vP P).adicCompletion D.host.F) → ℂ),
    Function.Injective ev ∧ (∀ f, RightInv K (ev f)) ∧
    (∀ k P, Formalism.MainNotions.IntegralHeckeForms.HkIdx (X := X) i k P → vP P ∈ S.Sp) ∧
    (∀ k P, Formalism.MainNotions.IntegralHeckeForms.HkIdx (X := X) i k P → hf k P ∈ Hecke ℂ (Kv (vP P) V.rank)) ∧
    ∀ k P, Formalism.MainNotions.IntegralHeckeForms.HkIdx (X := X) i k P → ∀ f, ev (Y.hkF i j b k P f) = hkGA S (vP P) (hf k P) (ev f)
end Concrete
section Checks
open Formalism.BasicNotions Formalism.L2.Theta
example {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (n k : ℕ) (ϖ : v.adicCompletion F)
    (hϖ : ϖ ≠ 0) : twist (1 : GL (Fin n) (v.adicCompletion F) →* ℂ) (Tj ℂ n (Ov F v) ϖ k) ∈ Hecke ℂ (Kv v n) :=
  hkN_fun_mem (fun _ _ => rfl) hϖ k
example {G : Type} [Group G] (S : Set G) (c : ℂ) : RightInv S (fun _ : G => c) := fun _ _ _ => rfl
end Checks
end Formalism.IndefR.NX


