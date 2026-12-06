-- Prove2me | solution 1 for GlobalTheory.FitHecke.heckeOpen_withLoc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:37:17.518561+00:00
-- url     : https://prove2.me/submissions/7be6e913-02d4-4ebb-b1d9-68c3d0f51057

import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Theorems.hex_45.hex_cc.Thm_Formalism_L2_sOf_spec
import Theorems.hex_be.hex_08.Thm_GlobalTheory_FitHecke_Q_conj_of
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
import Theorems.hex_4a.hex_6a.Thm_P2M_GlobalTheory_FitHecke_hypOutside_transport__c2eb52f8291e
import Theorems.hex_52.hex_89.Thm_P2M_GlobalTheory_FitHecke_jMt_inj__181aa7406952
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.FitHecke
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
theorem solution : ∀ (D : D7) (cf : CharFrame D) (jE : D.host.E →+* Qb) (A : SideA D cf jE) (low : Finset ℕ) (Pq : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E)) → PlE D.host) (S : RatDat D.ntw) (hL : ∀ j, ℕ → PlE D.host → Module.End D.what₂.LL (S.WL j)) (eig : ℕ → D.what₂.FT → ℕ → PlE D.host → ↥D.LL0) (θ : ∀ kk : Fin 2, Multiplicative (ZMod (D.host.g kk)) →* (↥D.LL0)ˣ) (Bs : SideB D cf A.row low Pq S hL eig θ) (M : MtFam D) (C : NChoice D) (tp : TupTied D cf C), ChoiceSide D cf M Bs.exp C tp → MtInput D M tp.tup C.Q → (∀ x : D.LL0, star (x : D.what₂.LL) ∈ D.LL0) → (∀ j g, ∃ z : ℤ, eExp D j g = z) → (∀ v, v ∈ placesOver D.host.E D.host.pde ∨ v ∈ placesOver D.host.E D.host.pde' → IsSplitPl D.host v) → GlobalTheory.RowTie.ChebSplit D.nd → ∀ (big : D.what₂.places.Pl → Finset ℂ) (L : LocAll (lay0 D)) (Sp : NdSpec A.pl M C big L.X L.T) (Au : AutSpec A M tp.tup Sp.iq L.Y L.C), ∃ Hk : HeckeOpen (withLoc L) (mtL L M) tp.tup, ∀ j h1 h2 π, Hk.au.cls j h1 h2 π = A.au.cls j h1 h2 π := by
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
