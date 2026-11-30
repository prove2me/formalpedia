-- Prove2me | Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemberFormsNonempty
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemberFormsNonempty
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T18:00:28.41193+00:00
-- url     : https://prove2.me/theorems/890aa225-33fb-5318-ab34-2b5e620fd726
-- title:
--   Exists Member Forms Nonempty
-- statement:
--   Definitions and structural lemmas for Exists Member Forms Nonempty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMemberFormsNonempty.lean

import Mathlib
import Definitions.hex_96.hex_4b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_FmZeroHLatEmpty
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_33.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsColumnChainNonempty
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism.BasicNotions NumberField
noncomputable section
namespace GlobalTheory.MemberTorsor
section Std
variable (K : Type) [Field K] [NumberField K] [StarRing K] (κ : Type) [Fintype κ] [DecidableEq κ]
@[reducible] def stdLat : HLat K where
  V := κ → K
  ι := κ
  b := Pi.basisFun K κ
  X := fun _ => 1
  L := Submodule.pi Set.univ (fun _ => (1 : Submodule (𝓞 K) K))
theorem stdLat_good : (stdLat K κ).Good := by
  refine ⟨fun v => ?_, ?_, ?_⟩
  · show IsUnit (Matrix.det (1 : Matrix κ κ ℂ))
    simp
  · show (Submodule.pi Set.univ (fun _ : κ => (1 : Submodule (𝓞 K) K))).FG
    refine Submodule.fg_pi (fun _ => ?_)
    rw [Submodule.one_eq_span]
    exact Submodule.fg_span_singleton _
  · show Submodule.span K ((Submodule.pi Set.univ (fun _ : κ => (1 : Submodule (𝓞 K) K)) :
      Submodule (𝓞 K) (κ → K)) : Set (κ → K)) = ⊤
    rw [eq_top_iff, ← (Pi.basisFun K κ).span_eq]
    refine Submodule.span_mono ?_
    rintro _ ⟨a, rfl⟩ c -
    by_cases h : c = a
    · subst h
      simp
    · simp [h]
variable {K}
def stdEmb (σ : K →+* ℂ) : (stdLat K κ).V →ₛₗ[σ] (κ → Unit → ℂ) where
  toFun x := fun c _ => σ ((show κ → K from x) c)
  map_add' x y := by funext c u; exact map_add σ _ _
  map_smul' a x := by funext c u; exact map_mul σ _ _
theorem stdEmb_basis (σ : K →+* ℂ) :
    LinearIndependent ℂ (fun a => stdEmb κ σ ((stdLat K κ).b a)) ∧
      Submodule.span ℂ (Set.range (fun a => stdEmb κ σ ((stdLat K κ).b a))) = ⊤ := by
  let B : Module.Basis κ ℂ (κ → Unit → ℂ) := (Pi.basisFun ℂ κ).map
    (LinearEquiv.piCongrRight fun _ => (LinearEquiv.funUnique Unit ℂ ℂ).symm)
  have h : (fun a => stdEmb κ σ ((stdLat K κ).b a)) = B := by
    funext a c u
    show σ ((Pi.basisFun K κ a) c) = _
    by_cases h : c = a
    · subst h; simp [B]
    · simp [B, h]
  rw [h]
  exact ⟨B.linearIndependent, B.span_eq⟩
def ipUnit : (Unit → ℂ) →ₗ⋆[ℂ] (Unit → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun x y => starRingEnd ℂ (x ()) * y ())
    (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp [mul_assoc])
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp; ring)
theorem stdEmb_norm (σ : K →+* ℂ) (x : (stdLat K κ).V) :
    (Formalism.HermitianLatticesTheory.majAt (stdLat K κ).b (stdLat K κ).X (InfinitePlace.mk σ) x x).re =
      (∑ c, ipUnit (stdEmb κ σ x c) (stdEmb κ σ x c)).re := by
  unfold Formalism.HermitianLatticesTheory.majAt Formalism.HermitianLatticesTheory.fcoord
  rw [Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  have h1 : ((stdLat K κ).X (InfinitePlace.mk σ))⁻¹.mulVec
      (Formalism.HermitianLatticesTheory.vecAt (stdLat K κ).b (InfinitePlace.mk σ) x) c =
      (InfinitePlace.mk σ).embedding ((show κ → K from x) c) := by
    show ((1 : Matrix κ κ ℂ)⁻¹.mulVec _) c = _
    rw [inv_one, Matrix.one_mulVec]
    rfl
  rw [h1]
  show (starRingEnd ℂ _ * _).re = (starRingEnd ℂ (σ _) * σ _).re
  rw [Complex.conj_mul', Complex.conj_mul', InfinitePlace.norm_embedding_eq, InfinitePlace.apply]
end Std
section Member
variable (R : Ranks) (ι : Type) [Fintype ι] [DecidableEq ι] (hc : ι → HCParam R)
  (T : ℕ) [hT : Fact T.Prime]
@[reducible] def chain : ColumnChain R ι hc where
  cls _ := ι → (ZMod T)ˣ
  stab _ _ := PUnit
  DGam := 1
  DGam_pos := Nat.one_pos
  dvd_DGam _ _ _ := by simp
  Y _ := Unit
  de _ _ _ := 1
  de_ne _ _ _ := one_ne_zero
  rhoDet _ _ := 1
  rhoDet' _ _ := 1
  rho_norm _ _ _ := norm_one
  rho'_norm _ _ _ := norm_one
  unf _ c c' := if c = c' then LinearMap.id else 0
  sSharp := (unitColumnChain R ι hc).sSharp
  sSharp_eq := (unitColumnChain R ι hc).sSharp_eq
  sDiv := (unitColumnChain R ι hc).sDiv
  sDiv_eq := (unitColumnChain R ι hc).sDiv_eq
def diamond (v : ι) : (ZMod T)ˣ →*
    (((ι → (ZMod T)ˣ) → Unit → ℂ) →ₗ[ℂ] ((ι → (ZMod T)ˣ) → Unit → ℂ)) where
  toFun a := LinearMap.funLeft ℂ (Unit → ℂ) (fun c => c * Pi.mulSingle v a)
  map_one' := by ext φ c u; simp [LinearMap.funLeft]
  map_mul' a b := by
    refine LinearMap.ext fun φ => funext fun c => ?_
    simp [LinearMap.funLeft, Pi.mulSingle_mul, mul_assoc]
@[reducible] def atT (hι : Fintype.card ι = R.f) : ColumnsAtT R (chain R ι hc T) where
  T := T
  T_prime := hT.out
  vT := ι
  card_vT := hι
  Fv _ := ZMod T
  card_Fv _ := ZMod.card T
  psiT _ := ZMod.stdAddChar
  psiT_ne _ := by
    simpa using ZMod.isPrimitive_stdAddChar T (one_ne_zero (α := ZMod T))
  rhoT v := diamond ι T v
  Mu0 := ⊤
  Mu0_fd := inferInstanceAs (FiniteDimensional ℂ (⊤ : Submodule ℂ ((ι → (ZMod T)ˣ) → Unit → ℂ)))
  Mu0_stable _ _ := le_top
  duStar := 1
  duStar_pos := Nat.one_pos
  Dstar := 1
  Dstar_pos := one_pos
  GamP := 2
  one_lt_gammaP := one_lt_two
@[reducible] def period : PeriodMap R (chain R ι hc T) where
  Mt := ℂ
  Wz := Unit → ℂ
  evz := LinearMap.proj (R := ℂ) (φ := fun _ : ι → (ZMod T)ˣ => Unit → ℂ) 1
  Wrow := Unit → Unit → ℂ
  lowerMap := LinearMap.pi fun _ => LinearMap.id
  period := (LinearMap.mul ℂ ℂ).comp ((LinearMap.proj (R := ℂ) (φ := fun _ : Unit => ℂ) ()).comp
    (LinearMap.proj (R := ℂ) (φ := fun _ : Unit => Unit → ℂ) ()))
def forms (hι : Fintype.card ι = R.f) (LL : Type) [Field LL] [NumberField LL] [StarRing LL]
    (embLL : LL →+* ℂ) (Pl : Rows.Places LL) :
    MemberForms LL embLL Pl ι hc (chain R ι hc T) (atT R ι hc T hι) (period R ι hc T) where
  lv i _ _ := Fin (R.N i) → ZMod T
  lv_rank i _ _ := Module.finrank_fin_fun (ZMod T)
  fv i v c := ((c v : (ZMod T)ˣ) : ZMod T) •
    LinearMap.proj (R := ZMod T) (φ := fun _ : Fin (R.N i) => ZMod T) ⟨0, R.N_pos i⟩
  fv_ne i v c h := by
    have := LinearMap.congr_fun h (fun _ => (1 : ZMod T))
    change ((c v : (ZMod T)ˣ) : ZMod T) * 1 = 0 at this
    simp at this
  up _ _ c _ := c
  upT _ _ _ _ := LinearEquiv.refl ℂ _
  lk i _ _ := Fin (R.N i) → ZMod T
  lk_rank i _ _ := Module.finrank_fin_fun (ZMod T)
  te i _ _ := Pi.single ⟨0, R.N_pos i⟩ 1
  te_ne i v c h := by
    have := congrFun h ⟨0, R.N_pos i⟩
    simp at this
  dn _ _ c _ := c
  dnT _ _ _ _ := LinearEquiv.refl ℂ _
  dil _ v a c := c * Pi.mulSingle (M := fun _ : ι => (ZMod T)ˣ) v a
  dilT _ _ _ _ := LinearEquiv.refl ℂ _
  dil_one _ v c := by rw [Pi.mulSingle_one, mul_one]
  dil_mul _ v a b c := by rw [Pi.mulSingle_mul, mul_comm (Pi.mulSingle _ _), ← mul_assoc]
  dil_fv i v a c := ⟨LinearEquiv.refl _ _, by
    refine LinearMap.ext fun x => ?_
    simp only [Pi.mul_apply, Pi.mulSingle_eq_same, Units.val_mul, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.refl_apply, smul_eq_mul]
    ring⟩
  dil_stab _ _ _ _ := rfl
  rhoT_dil _ _ _ _ := rfl
  tauOf _ := Equiv.refl ι
  seenP _ := true
  lam j τ := Examples₂.lamOf (hc τ) j
  lam_eq j hj τ i := Examples₂.lamOf_eq (hc τ) j hj i
  sg _ := ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  Fi _ := ⊤
  Fi_zero := rfl
  ipV _ _ := ipUnit
  lat _ := stdLat LL (ι → (ZMod T)ˣ)
  lat_good _ := stdLat_good LL _
  emb _ := stdEmb _ embLL
  emb_basis _ := stdEmb_basis _ embLL
  emb_norm i x := by
    rw [stdEmb_norm]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    have : (chain R ι hc T).wt i c = 1 := by
      show ((Nat.card PUnit : ℕ) : ℂ)⁻¹ = 1
      simp
    rw [this, one_mul]
  rhoT_lat v a x hx :=
    ⟨fun c => x (c * Pi.mulSingle (M := fun _ : ι => (ZMod T)ˣ) v a),
      fun _ _ => hx _ (Set.mem_univ _), rfl⟩
  Bw _ w _ := locW Pl w (stdLat LL (ι → (ZMod T)ˣ)).L
  Bw_span _ w _ := by
    rw [eq_top_iff, ← (stdLat_good LL (ι → (ZMod T)ˣ)).2.2]
    exact Submodule.span_mono Submodule.subset_span
  clsP := Unit
  stabilizer₂ _ := PUnit
  til _ := (1 : ι → (ZMod T)ˣ)
  stabMap _ := MonoidHom.id PUnit
  stabMap_inj _ := Function.injective_id
  evz_til _ _ h := h ()
  ptC := ⊤
  ipP := (ipUnit.comp (LinearMap.proj (R := ℂ) (φ := fun _ : Unit => Unit → ℂ) ())).compl₂
    (LinearMap.proj (R := ℂ) (φ := fun _ : Unit => Unit → ℂ) ())
  ptLat := stdLat LL Unit
  ptLat_good := stdLat_good LL _
  ptEmb := stdEmb _ embLL
  ptEmb_basis := stdEmb_basis _ embLL
  ptEmb_norm x := by
    rw [stdEmb_norm, Fintype.sum_unique]
    rfl
  beOn _ := 1
  beOn_nonneg _ := zero_le_one
  thFree _ _ _ _ := 1
  thFree_nonneg _ _ _ _ := zero_le_one
end Member
end GlobalTheory.MemberTorsor
namespace GlobalTheory
end GlobalTheory


