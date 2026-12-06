-- Prove2me | solution 1 for GlobalTheory.T.galois_family_local_global
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:07:04.79553+00:00
-- url     : https://prove2.me/submissions/fbf3f334-b748-4830-8bb4-7d3f76ec4db3

import Mathlib
import Definitions.hex_ce.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyLocalGlobal
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_55.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisFamilyLocalGlobalStatement
import Theorems.hex_45.hex_cc.Thm_Formalism_L2_sOf_spec
import Theorems.hex_ec.hex_ef.Thm_GlobalTheory_FitHecke_Q_same_of
import Theorems.hex_61.hex_55.Thm_GlobalTheory_FitHecke_commute_gens
import Theorems.hex_e5.hex_29.Thm_GlobalTheory_FitHecke_disjoint_part_off
import Theorems.hex_2e.hex_a5.Thm_GlobalTheory_FitHecke_gPl_sub_badPl
import Theorems.hex_96.hex_1a.Thm_GlobalTheory_FitHecke_genAt_of_splitOut
import Theorems.hex_b9.hex_ef.Thm_GlobalTheory_FitHecke_hypOutside_mono
import Theorems.hex_d2.hex_48.Thm_GlobalTheory_FitHecke_infG_etaT
import Theorems.hex_89.hex_79.Thm_GlobalTheory_FitHecke_mem_locs_self
import Theorems.hex_d3.hex_bd.Thm_GlobalTheory_FitHecke_mt_transport
import Theorems.hex_53.hex_39.Thm_GlobalTheory_FitHecke_off_mapsTo
import Theorems.hex_85.hex_25.Thm_GlobalTheory_FitHecke_qPl_sub
import Theorems.hex_f2.hex_3a.Thm_GlobalTheory_FitHecke_rational_of
import Theorems.hex_ba.hex_32.Thm_GlobalTheory_FitHecke_real_transport
import Theorems.hex_a5.hex_a4.Thm_GlobalTheory_FitHecke_sameO_of
import Theorems.hex_53.hex_5e.Thm_GlobalTheory_FitHecke_sep_of
import Theorems.hex_9f.hex_f4.Thm_GlobalTheory_SysFin_eigSet_restrict
import Theorems.hex_f1.hex_3e.Thm_GlobalTheory_SysFin_eigSet_transport
import Theorems.hex_a5.hex_3c.Thm_GlobalTheory_SysFin_exists_intCast_mem
import Theorems.hex_6f.hex_50.Thm_GlobalTheory_SysFin_finite_intCast_mem
import Theorems.hex_29.hex_6d.Thm_GlobalTheory_SysFin_intCast_mem_conj
import Theorems.hex_2f.hex_66.Thm_GlobalTheory_SysFin_intCast_mem_of_dvd
import Theorems.hex_48.hex_da.Thm_GlobalTheory_SysFin_intCast_mem_over
import Theorems.hex_b9.hex_25.Thm_GlobalTheory_T_heckeDoubleCosetOperators_standardFacts
import Theorems.hex_ca.hex_70.Thm_GlobalTheory_T_heckeEigenvalueSystemSet_finite
import Theorems.hex_b2.hex_32.Thm_GlobalTheory_T_localisationPointEigenSystem_mem
import Theorems.hex_c2.hex_bc.Thm_P2M_GlobalTheory_FitHecke_isConjPl_symm__1759e1cf9db7
import Theorems.hex_b0.hex_d9.Thm_ReciprocityTheory_Aut_SplitPlace_w_under
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
namespace GlobalTheory.FitHecke
section Gen
variable {D : D7} {M : MtFam D}
theorem Q_conj_of (T : NormalizedLocalCompatibility D M) (i : D.nd.Loc) (w w' : PlE D.host) (hc : IsConjPl D.host w w')
    (hw : w ∈ D.nd.Q i) : w' ∈ D.nd.Q i := by
  have hi := mem_locs_self (D := D) i
  rw [T.Q_eq _ _ i hi] at hw ⊢
  exact T.B.Qc_conj _ _ w' w hw (isConjPl_symm' hc)
end Gen
end GlobalTheory.FitHecke
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Module Module.End
namespace Formalism.L2
end Formalism.L2
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
namespace GlobalTheory.FitHecke
section Gen
variable {D : D7} {M : MtFam D}
theorem jMt_inj' (μ : D.what₂.Tup) (j : ℕ) : Function.Injective (D.what₂.jMt μ j) := by
  classical
  let b := Module.Free.chooseBasis D.what₂.LL (D.what₂.MtL μ j)
  have hb := (D.what₂.jMt_basis μ j b).1
  have : Finite (Module.Free.ChooseBasisIndex D.what₂.LL (D.what₂.MtL μ j)) := hb.finite
  haveI := Fintype.ofFinite (Module.Free.ChooseBasisIndex D.what₂.LL (D.what₂.MtL μ j))
  refine (injective_iff_map_eq_zero (D.what₂.jMt μ j)).2 fun y hy => ?_
  have hsum := b.sum_repr y
  rw [← hsum, map_sum] at hy
  simp only [LinearMap.map_smulₛₗ] at hy
  have hz := Fintype.linearIndependent_iff.1 hb _ hy
  rw [← hsum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [(map_eq_zero_iff _ D.what₂.embLL.injective).1 (hz a), zero_smul]
end Gen
end GlobalTheory.FitHecke
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
namespace GlobalTheory.FitHecke
section Gen
variable {D : D7} {M : MtFam D}
theorem hT_of (T : NormalizedLocalCompatibility D M) (hstd : HeckeStd T.B)
    (hact : ∀ j w i (h : i ∈ D.nd.locs j w) v k, GenAt D (D.what₂.places.resChar w) (T.B.Qc j w) v k → ∀ z,
      T.Psi j w i h (((D.nd.act i (D.nd.hT i v k)).baseChange (FractionRing (D.nd.O i))) z) =
        T.B.hK j w v k (T.Psi j w i h z)) (i : D.nd.Loc) (v : PlE D.host) (k : ℕ) (s : SplitPlace D.host.E)
    (ϖ : s.v.adicCompletion (maximalRealSubfield D.host.E)) (hv : SplitOut D.nd i v) (hc : IsConjPl D.host v s.w)
    (hu : IsUnif D.host.E s.v ϖ) (hk1 : 1 ≤ k) (hk2 : k ≤ D.R.nV) (x x' : D.what₂.MtL (D.nd.mu i) (D.nd.j i))
    (hx : (M.loc i).real (D.what₂.jMt (D.nd.mu i) (D.nd.j i) x') =
      NG.tN (M.loc i).J s ϖ k ((M.loc i).real (D.what₂.jMt (D.nd.mu i) (D.nd.j i) x))) :
    D.nd.prMt i x' = ((D.nd.act i (D.nd.hT i v k)).baseChange (FractionRing (D.nd.O i))) (D.nd.prMt i x) := by
  have hi := mem_locs_self (D := D) i
  have hg := genAt_of_splitOut T hv hk1 hk2
  have a1 := (D.nd.j_range i).1
  have a2 := (D.nd.j_range i).2
  have H1 := real_transport (M := M) a1 a2 (T.B.hL (D.nd.j i) (D.nd.w i) v k) s ϖ k
    (T.B.hL_def (D.nd.j i) (D.nd.w i) a1 a2 v k s ϖ hg hc hu) (D.nd.mu i) (D.nd.j i) (mtL_eq D hi) (D.nd.mu_w i) rfl
    a1 a2 x
  have hx' : x' = cast (mtL_eq D hi).symm (T.B.hL (D.nd.j i) (D.nd.w i) v k (cast (mtL_eq D hi) x)) :=
    ((M.loc i).real_inj.comp (jMt_inj' _ _)) (hx.trans H1.symm)
  have hcx : castMt D hi x' = T.B.hL (D.nd.j i) (D.nd.w i) v k (castMt D hi x) := by
    rw [hx']; unfold castMt; exact cast_cast _ _ _
  have hS := commute_gens T hstd (D.nd.w i) a1 a2
  have hinj : Function.Injective (algebraMap (T.B.Oc (D.nd.j i) (D.nd.w i))
      (FractionRing (T.B.Oc (D.nd.j i) (D.nd.w i)))) := IsFractionRing.injective _ _
  apply T.Psi_inj _ _ i hi
  rw [← sub_eq_zero]
  have hpart : T.Psi _ _ i hi (D.nd.prMt i x') -
      T.Psi _ _ i hi (((D.nd.act i (D.nd.hT i v k)).baseChange (FractionRing (D.nd.O i))) (D.nd.prMt i x)) ∈
      NCov.part (heckeAlg T.B (D.nd.j i) (D.nd.w i)) (T.mx _ _ i) :=
    (T.Psi_range _ _ i hi _).2 ⟨_, map_sub (T.Psi _ _ i hi) _ _⟩
  have hoff : T.Psi _ _ i hi (D.nd.prMt i x') -
      T.Psi _ _ i hi (((D.nd.act i (D.nd.hT i v k)).baseChange (FractionRing (D.nd.O i))) (D.nd.prMt i x)) ∈
      NCov.off (heckeAlg T.B (D.nd.j i) (D.nd.w i)) (T.mx _ _ i) := by
    rw [hact _ _ i hi v k hg]
    have o1 := T.Psi_pr _ _ i hi x'
    have o2 := off_mapsTo hS (T.mx _ _ i) ⟨T.B.hK _ _ v k, Algebra.subset_adjoin ⟨v, k, hg, rfl⟩⟩ (T.Psi_pr _ _ i hi x)
    have e : T.Psi _ _ i hi (D.nd.prMt i x') - T.B.hK _ _ v k (T.Psi _ _ i hi (D.nd.prMt i x)) =
        (T.Psi _ _ i hi (D.nd.prMt i x') - T.B.iV _ _ (castMt D hi x')) -
          T.B.hK _ _ v k (T.Psi _ _ i hi (D.nd.prMt i x) - T.B.iV _ _ (castMt D hi x)) := by
      rw [map_sub, T.B.hK_def, ← hcx]; abel
    rw [e]; exact Submodule.sub_mem _ o1 o2
  exact (Submodule.disjoint_def.1 (disjoint_part_off hinj hS _)) _ hpart hoff
end Gen
end GlobalTheory.FitHecke
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
namespace GlobalTheory.FitHecke
section Gen
variable {D : D7} {M : MtFam D}
theorem hypOutside_transport' {μ μ' : D.what₂.Tup} {j j' : ℕ} (hμ : μ = μ') (hj : j = j')
    (a1 : 1 ≤ j) (a2 : j ≤ D.R.m) (b1 : 1 ≤ j') (b2 : j' ≤ D.R.m)
    (B : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)))) :
    NG.HypOutside (M μ j a1 a2).J (M μ j a1 a2).χ B → NG.HypOutside (M μ' j' b1 b2).J (M μ' j' b1 b2).χ B := by
  subst hμ; subst hj; exact id
end Gen
end GlobalTheory.FitHecke
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
namespace GlobalTheory.FitHecke
set_option synthInstance.maxHeartbeats 400000
theorem heckeOpen_withLoc : ∀ (D : D7) (cf : CharFrame D) (jE : D.host.E →+* Qb) (A : SideA D cf jE) (low : Finset ℕ) (Pq : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → PlE D.host) (S : RatDat D.ntw) (hL : ∀ j, ℕ → PlE D.host → Module.End D.what₂.LL (S.WL j)) (eig : ℕ → D.what₂.FT → ℕ → PlE D.host → ↥D.LL0) (θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (↥D.LL0)ˣ) (Bs : SideB D cf A.row low Pq S hL eig θ) (M : MtFam D) (C : NChoice D) (tp : TupTied D cf C), ChoiceSide D cf M Bs.exp C tp → MtInput D M tp.tup C.Q → (∀ x : D.LL0, star (x : D.what₂.LL) ∈ D.LL0) → (∀ j g, ∃ z : ℤ, eExp D j g = z) → (∀ v, v ∈ placesOver D.host.E D.host.pde ∨ v ∈ placesOver D.host.E D.host.pde' → IsSplitPl D.host v) → GlobalTheory.RowTie.ChebSplit D.nd → ∀ (big : D.what₂.places.Pl → Finset ℂ) (L : LocAll (lay0 D)) (Sp : NdSpec A.pl M C big L.X L.T) (Au : AutSpec A M tp.tup Sp.iq L.Y L.C), ∃ Hk : HeckeOpen (withLoc L) (mtL L M) tp.tup, ∀ j h1 h2 π, Hk.au.cls j h1 h2 π = A.au.cls j h1 h2 π := by
  intro D cf jE A low Pq S hL eig θ Bs M C tp hCh hMt hstar hexp hsplit hcheb big L Sp Au
  have hjf : ∀ i : L.X.Loc, L.X.j i - 1 + 1 = L.X.j i := fun i => by have := L.X.j_range i; omega
  let jf : L.X.Loc → Fin D.R.m := fun i => ⟨L.X.j i - 1, by have := L.X.j_range i; omega⟩
  let cover : NormalizedLocalCompatibility (withLoc L) (mtL L M) :=
    { B := { Sp.B with }
      Q_eq := Sp.Q_eq
      mx := Sp.mx
      mx_max := Sp.mx_max
      mx_inj := Sp.mx_inj
      mx_all := Sp.mx_all
      phO := Sp.phO
      phK := Sp.phK
      phK_alg := Sp.phK_alg
      phK_emb := Sp.phK_emb
      Psi := Sp.Psi
      Psi_inj := Sp.Psi_inj
      Psi_range := Sp.Psi_range
      Psi_pr := Sp.Psi_pr
      ptX := Sp.ptX
      ptX_hT := Sp.ptX_hT
      iotaC := Sp.iotaC
      iotaC_coh := fun j w i h z => by
        have e1 : (withLoc L).naut.iotaQ i = Sp.iq i := Au.iotaQ i
        have e2 : (withLoc L).naut.iotaQC i = qCast ((withLoc L).nd.w_l i) (A.pl.ι ((withLoc L).nd.w i)) := Au.iotaQC i
        unfold iotaOC
        rw [RingHom.comp_apply, RingHom.comp_apply, e1, e2]
        exact Sp.iotaC_coh j w i h z }
  have hstd : HeckeStd cover.B := Sp.std
  refine ⟨{ hecke := ?_, av := { S := Au.S, irr := Au.irr, inj := Au.inj, surj := Au.surj, typeV := Au.typeV, ptV := Au.ptV }, au := { A.au with }, emb := Au.emb, rational := rational_of cover, level := ?_, data := { bj := Sp.bj, bj_span := Sp.bj_span, bj_rel := fun i c => Sp.bj_rel i (sOf _ i) (sOf_spec _ i) c }, cover := cover }, fun j h1 h2 π => rfl⟩
  · refine { J_hyp := fun i => ?_
             hT := hT_of cover hstd Sp.act_hK
             sameO := sameO_of cover
             sep := sep_of cover hstd
             Q_conj := Q_conj_of cover
             Q_same := Q_same_of cover fun j j' w => (Sp.Qc_eq j w).trans (Sp.Qc_eq j' w).symm }
    have h0 := hMt.hyp (L.X.w i) (jf i)
    have h1 := hypOutside_transport' (M := M) (L.X.mu_w i).symm (hjf i) _ _ (L.X.j_range i).1 (L.X.j_range i).2 _ h0
    refine hypOutside_mono (D := withLoc L) _ _ ?_ h1
    have hi := mem_locs_self (D := withLoc L) i
    have hQe : C.Q (L.X.w i) = L.X.Q i := ((Sp.Q_eq _ _ i hi).trans (Sp.Qc_eq _ _)).symm
    intro v hv
    rcases hv with hv | hv
    · exact gPl_sub_badPl (D := withLoc L) i hv
    · obtain ⟨w', hov, hw'⟩ := qPl_sub tp (L.X.w i) (L.X.w_tw i) (jf i) hv
      refine ⟨w', hov, ?_⟩
      rcases hw' with hQ | hp
      · left
        rw [hQe] at hQ
        exact hQ
      · right; right
        rw [L.X.w_l i] at hp
        exact hp
  · refine { prod := ?_, para := ?_, uni := ?_, wt := ?_, hyp := ?_ }
    · exact fun i => mt_transport M (fun μ j m => NG.IsProdLevel m.J) (L.X.mu_w i).symm (hjf i) _ _ _ _
        (hMt.prod (L.X.w i) (jf i))
    · exact fun i j hj => mt_transport M (fun μ jj m => ∀ v ∈ qPl D (tp.tup μ j),
        ∃ (s : SplitPlace D.host.E) (ξ : (s.v.adicCompletion (maximalRealSubfield D.host.E))ˣ →* ℂˣ), s.v = v ∧
          NG.IsCompAt (tp.tup μ j) s ξ ∧ NG.LevelPara m.J m.χ s D.R.r ξ) (L.X.mu_w i).symm hj _ _ _ _
        (hMt.para (L.X.w i) j)
    · exact fun i j hj => mt_transport M (fun μ jj m => ∀ (k : Fin 2) (v : D.nd.PlG k) (s : SplitPlace D.host.E),
        s.w = D.naut.plGw k v → ∃ (ψ₀ : AddChar (s.v.adicCompletion (maximalRealSubfield D.host.E)) ℂ)
          (ξ : (s.v.adicCompletion (maximalRealSubfield D.host.E))ˣ →* ℂˣ), NG.IsPsi0 s ψ₀ ∧
          NG.IsCompAt (tp.tup μ j) s ξ ∧ NG.LevelUni m.J m.χ s D.R.r ψ₀ ξ) (L.X.mu_w i).symm hj _ _ _ _
        (hMt.uni (L.X.w i) j)
    · intro μ j t sh a lam hinf hdual hhw
      have e := infG_etaT A.chr t
      have hsh : sh = 1 / 2 := by
        have := Multiset.singleton_inj.1 (hinf.symm.trans e)
        rw [this]; push_cast; ring
      rw [hsh]
      exact hMt.wt μ j t a lam hdual hhw
    · exact fun i j hj => mt_transport M (fun μ jj m => NG.HypOutside m.J m.χ (gPl D ∪ qPl D (tp.tup μ j)))
        (L.X.mu_w i).symm hj _ _ _ _ (hMt.hyp (L.X.w i) j)
end GlobalTheory.FitHecke
end
end
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
namespace GlobalTheory.SysFin
open GlobalTheory.CoefDuty
open Classical
theorem ptSys_finite : ∀ (D : D7) (cf : CharFrame D) (jE : D.host.E →+* Qb) (A : SideA D cf jE) (low : Finset ℕ) (Pq : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → PlE D.host) (S : RatDat D.ntw) (hL : ∀ j, ℕ → PlE D.host → Module.End D.what₂.LL (S.WL j)) (eig : ℕ → D.what₂.FT → ℕ → PlE D.host → ↥D.LL0) (θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (↥D.LL0)ˣ) (Bs : SideB D cf A.row low Pq S hL eig θ) (M : MtFam D) (C : NChoice D) (tp : TupTied D cf C), ChoiceSide D cf M Bs.exp C tp → MtInput D M tp.tup C.Q → (∀ x : D.LL0, star (x : D.what₂.LL) ∈ D.LL0) → (∀ j g, ∃ z : ℤ, eExp D j g = z) → (∀ v, v ∈ placesOver D.host.E D.host.pde ∨ v ∈ placesOver D.host.E D.host.pde' → IsSplitPl D.host v) → GlobalTheory.RowTie.ChebSplit D.nd → ∀ w : D.what₂.places.Pl, ∃ (F : Finset (PlE D.host)) (Sy : Finset (PlE D.host → ℕ → ℂ)), ∀ (big : D.what₂.places.Pl → Finset ℂ) (L : LocAll (lay0 D)) (Sp : NdSpec A.pl M C big L.X L.T), AutSpec A M tp.tup Sp.iq L.Y L.C → ∀ (i : (withLoc L).nd.Loc) (x : (withLoc L).nd.X i), (withLoc L).nd.w i = w → ∃ c ∈ Sy, ∀ v, v ∉ F → ∀ k, GlobalTheory.CoefDuty.ptSys (withLoc L) i x v k = c v k := by
  intro D cf jE A low Pq S hL eig θ Bs M C tp hCh hMt hstar hexp hsplit hcheb w
  by_cases hw0 : D.what₂.muAt w = D.what₂.mu0
  · refine ⟨∅, ∅, fun big L Sp Au i x hi => absurd hw0 ?_⟩
    have := L.X.w_tw i
    rw [show L.X.w i = w from hi] at this
    exact this
  choose nq hnq0 hnqm using fun q : PlE D.host => exists_intCast_mem q
  set N : ℤ := (D.host.g 0 : ℤ) * (D.host.g 1 : ℤ) * (D.host.pde : ℤ) * (D.host.pde' : ℤ) * ∏ q ∈ C.Q w, nq q with hNdef
  have hN : N ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
    · exact_mod_cast (D.host.g_prime 0).ne_zero
    · exact_mod_cast (D.host.g_prime 1).ne_zero
    · exact_mod_cast D.host.pde_prime.ne_zero
    · exact_mod_cast D.host.pde'_prime.ne_zero
    · exact Finset.prod_ne_zero_iff.2 fun q _ => hnq0 q
  have hfinN := finite_intCast_mem (K := D.host.E) N hN
  set F : Finset (PlE D.host) := hfinN.toFinset with hFdef
  have hF : ∀ v : PlE D.host, v ∉ F → (N : 𝓞 D.host.E) ∉ v.asIdeal := fun v hv h => hv (hfinN.mem_toFinset.2 h)
  set l := D.what₂.places.resChar w with hldef
  set Q' : Finset (PlE D.host) := C.Q w ∪ F with hQ'

  have hB : ∀ (j : Fin D.R.m) v k (s : SplitPlace D.host.E), GenAt D l Q' v k → IsConjPl D.host v s.w →
      s.v ∉ gPl D ∪ qPl D (tp.tup (D.what₂.muTw w) j) := by
    intro j v k s hg hc hs
    have hvF : v ∉ F := fun h => hg.2.2.2.1 (Finset.mem_union_right _ h)
    have key : ∀ (w' : PlE D.host) (n : ℤ), NG.OverPl w' s.v → n ∣ N → (n : 𝓞 D.host.E) ∉ w'.asIdeal := by
      intro w' n hov hd hn
      apply hF v hvF
      apply intCast_mem_of_dvd hd
      rw [intCast_mem_conj hc, intCast_mem_over s.w_under]
      exact (intCast_mem_over hov n).1 hn
    rcases hs with ⟨w', hov, k0, hk0⟩ | hq
    · refine key w' (D.host.g k0) hov ?_ (by exact_mod_cast hk0)
      fin_cases k0
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
    · obtain ⟨w', hov, hw'⟩ := GlobalTheory.FitHecke.qPl_sub tp w hw0 j hq
      rcases hw' with hQ | hp
      · exact key w' (nq w') hov (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ hQ) _) (hnqm w')
      · split_ifs at hp
        · exact key w' D.host.pde' hov (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (by exact_mod_cast hp)
        · exact key w' D.host.pde hov (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) (by exact_mod_cast hp)
  have hfin : ∀ j : Fin D.R.m, (EigSet (M (D.what₂.muTw w) (j.1 + 1) (by omega) (by omega)) l Q').Finite := fun j =>
    GlobalTheory.T.heckeEigenvalueSystemSet_finite GlobalTheory.T.heckeDoubleCosetOperators_standardFacts D _ _ _ l Q' _ (hMt.hyp w j) (hB j)
  refine ⟨F, Finset.univ.biUnion fun j : Fin D.R.m => (hfin j).toFinset, fun big L Sp Au i x hi => ?_⟩
  obtain ⟨Hk, -⟩ := GlobalTheory.FitHecke.heckeOpen_withLoc D cf jE A low Pq S hL eig θ Bs M C tp hCh hMt hstar hexp hsplit hcheb big L Sp Au
  have hpt := GlobalTheory.T.localisationPointEigenSystem_mem (withLoc L) (mtL L M) Hk.av i x
  have hwi : L.X.w i = w := hi
  have hl : L.X.l i = l := by rw [← L.X.w_l i, hwi]
  have hmem := GlobalTheory.FitHecke.mem_locs_self (D := withLoc L) i
  have hQ : L.X.Q i = C.Q w := by rw [← hwi]; exact (Sp.Q_eq _ _ i hmem).trans (Sp.Qc_eq _ _)
  have hj := L.X.j_range i
  let jf : Fin D.R.m := ⟨L.X.j i - 1, by omega⟩
  have hpt' : ptSys (withLoc L) i x ∈ EigSet (M (L.X.mu i) (L.X.j i) hj.1 hj.2) l (C.Q w) := by
    rw [← hl, ← hQ]; exact hpt
  have hpt'' := eigSet_transport M ((L.X.mu_w i).trans (by rw [hwi])) (show L.X.j i = jf.1 + 1 by simp [jf]; omega)
    hj.1 hj.2 (by omega) (by omega) l (C.Q w) _ hpt'
  refine ⟨fun v k => if GenAt D l Q' v k then ptSys (withLoc L) i x v k else 0, ?_, ?_⟩
  · refine Finset.mem_biUnion.2 ⟨jf, Finset.mem_univ _, (hfin jf).mem_toFinset.2 ?_⟩
    exact eigSet_restrict _ l Finset.subset_union_left hpt''
  · intro v hv k
    show _ = if GenAt D l Q' v k then _ else _
    split_ifs with hg
    · rfl
    · unfold ptSys
      rw [if_neg]
      intro hg'
      apply hg
      have hg2 : GenAt D l (C.Q w) v k := by rw [← hl, ← hQ]; exact hg'
      exact ⟨hg2.1, hg2.2.1, hg2.2.2.1, fun h => (Finset.mem_union.1 h).elim hg2.2.2.2.1 hv, hg2.2.2.2.2⟩
end GlobalTheory.SysFin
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (cf : CharFrame D) (jE : D.host.E →+* Qb) (A : SideA D cf jE) (low : Finset ℕ) (Pq : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → PlE D.host) (S : RatDat D.ntw) (hL : ∀ j, ℕ → PlE D.host → Module.End D.what₂.LL (S.WL j)) (eig : ℕ → D.what₂.FT → ℕ → PlE D.host → ↥D.LL0) (θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (↥D.LL0)ˣ) (Bs : SideB D cf A.row low Pq S hL eig θ) (M : MtFam D) (C : NChoice D) (tp : TupTied D cf C), ChoiceSide D cf M Bs.exp C tp → MtInput D M tp.tup C.Q → (∀ x : D.LL0, star (x : D.what₂.LL) ∈ D.LL0) → (∀ j g, ∃ z : ℤ, eExp D j g = z) → (∀ v, v ∈ placesOver D.host.E D.host.pde ∨ v ∈ placesOver D.host.E D.host.pde' → IsSplitPl D.host v) → GlobalTheory.RowTie.ChebSplit D.nd → ∀ w : D.what₂.places.Pl, ∃ (F : Finset (PlE D.host)) (Sy : Finset (PlE D.host → ℕ → ℂ)), ∀ (big : D.what₂.places.Pl → Finset ℂ) (L : LocAll (lay0 D)) (Sp : NdSpec A.pl M C big L.X L.T), AutSpec A M tp.tup Sp.iq L.Y L.C → ∀ (i : (withLoc L).nd.Loc) (x : (withLoc L).nd.X i), (withLoc L).nd.w i = w → ∃ c ∈ Sy, ∀ v, v ∉ F → ∀ k, GlobalTheory.CoefDuty.ptSys (withLoc L) i x v k = c v k := by
  first | exact @GlobalTheory.SysFin.ptSys_finite | exact GlobalTheory.SysFin.ptSys_finite | (intros; apply GlobalTheory.SysFin.ptSys_finite <;> assumption)
