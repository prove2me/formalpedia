-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.Lsh_quot_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:07:04.611911+00:00
-- url     : https://prove2.me/submissions/5f9db8cd-aae5-4fa8-8c72-9ca55f7714fe

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_10.hex_ba.Thm_Formalism_L2_Col_Deco_Ok_mem_L
import Theorems.hex_25.hex_bc.Thm_Formalism_L2_Col_Deco_Ok_N_le_Lsh
import Theorems.hex_61.hex_ca.Thm_Formalism_L2_Col_Deco_Ok_smul_Lsh_mem_N
import Theorems.hex_5f.hex_27.Thm_Formalism_L2_Col_inv_integral
import Theorems.hex_2e.hex_66.Thm_Formalism_L2_Col_Deco_Ok_smul_mem_kerAt
import Theorems.hex_3d.hex_2f.Thm_Formalism_L2_Col_Deco_Ok_exists_dualBasis
import Theorems.hex_fe.hex_90.Thm_Formalism_L2_Col_Deco_Ok_f_sum_dualBasis
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e3.hex_e6.Thm_Formalism_HermitianLatticesTheory_neighbourConstruct_mem_inv
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco.Ok
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (hc : ∀ P Q : ST, Q.1 ≠ conjPrime₂ P.1) :
    Nonempty ((d.Lsh ⧸ d.L.submoduleOf d.Lsh) ≃ₗ[𝓞 E]
      ((∀ P : ST, 𝓞 E ⧸ P.1.asIdeal) × (∀ P : ST, 𝓞 E ⧸ (conjPrime₂ P.1).asIdeal))) := by
  classical
  obtain ⟨e, h1, h2, h3⟩ := hd.exists_dualBasis
  have hdN : dual (hStd E n) d.N = d.N := hd.uni

  have hle : ∀ P : ST, d.Lsh ≤ d.at P.1 := by
    intro P
    have hex : ∀ Q : ST, ∃ a : 𝓞 E, a ∉ P.1.asIdeal ∧ a ∈ (conjPrime₂ Q.1).asIdeal := by
      intro Q
      obtain ⟨a, ha, ha'⟩ := exists_mem_notMem (P := conjPrime₂ Q.1) (Q := P.1) (hc Q P).symm
      exact ⟨a, ha', ha⟩
    choose a ha ha' using hex
    intro y hy
    refine (mem_locP _ _ _).2 ⟨∏ Q : ST, a Q, fun h' => ?_, hd.smul_Lsh_mem_N (fun Q => ?_) hy⟩
    · obtain ⟨Q, -, hQ⟩ := (Ideal.IsPrime.prod_mem_iff (hp := P.1.isPrime)).1 h'
      exact ha Q hQ
    · have : (∏ Q : ST, a Q) ∈ (conjPrime₂ Q.1).asIdeal :=
        Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem a (Finset.mem_univ Q)) (ha' Q)
      exact this

  have hunif : ∀ P : ST, ∃ t ∈ (conjPrime₂ P.1).asIdeal, t ∉ (conjPrime₂ P.1).asIdeal ^ 2 := by
    intro P
    obtain ⟨t, ht, ht'⟩ := Ideal.exists_mem_pow_notMem_pow_succ (conjPrime₂ P.1).asIdeal (conjPrime₂ P.1).ne_bot
      (conjPrime₂ P.1).isPrime.ne_top 1
    exact ⟨t, by simpa using ht, ht'⟩
  choose t ht ht2 using hunif

  have hpe : ∀ (P : ST) (p : 𝓞 E), p ∈ P.1.asIdeal → p • e P ∈ d.L := by
    intro P p hp
    rw [hd.mem_L]
    refine ⟨Submodule.smul_mem _ p (h1 P), fun Q => ?_⟩
    rw [hd.f_smul Q p _ (le_locP _ _ (h1 P))]
    by_cases hQ : Q = P
    · subst hQ
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hp, zero_mul]
    · rw [h3 P Q hQ, mul_zero]
  have hinv : ∀ (P : ST), ∀ y ∈ d.Lsh, hStd E n (e P) y ∈ invIdeal (K := E) (conjPrime₂ P.1).asIdeal := by
    intro P y hy
    rw [neighbourConstruct_mem_inv]
    intro p hp
    have e1 : algebraMap (𝓞 E) E p * hStd E n (e P) y = hStd E n (cO E p • e P) y := by
      rw [hStd_osmul_left, cO_cO, ← algebraMap_smul E p y, LinearMap.map_smul, smul_eq_mul]
    rw [e1]
    exact Submodule.mem_one.1 ((mem_dual _ y).1 hy _ (hpe P _ hp))
  have hint : ∀ (P : ST), ∀ y ∈ d.Lsh, ∃ r : 𝓞 E,
      algebraMap (𝓞 E) E r = algebraMap (𝓞 E) E (t P) * hStd E n (e P) y := fun P y hy =>
    neighbourConstruct_mem_inv.1 (hinv P y hy) (t P) (ht P)

  let ψ : d.Lsh →ₗ[𝓞 E] (∀ P : ST, 𝓞 E ⧸ (conjPrime₂ P.1).asIdeal) :=
    { toFun := fun y P => redP (conjPrime₂ P.1) (algebraMap (𝓞 E) E (t P) * hStd E n (e P) y.1)
      map_add' := by
        intro y z
        funext P
        obtain ⟨r, hr⟩ := hint P y.1 y.2
        obtain ⟨r', hr'⟩ := hint P z.1 z.2
        change redP _ (_ * hStd E n (e P) (y.1 + z.1)) = redP _ _ + redP _ _
        rw [map_add, mul_add, ← hr, ← hr']
        exact reduction_add (IntAt.coe _ _) (IntAt.coe _ _)
      map_smul' := by
        intro a y
        funext P
        obtain ⟨r, hr⟩ := hint P y.1 y.2
        change redP _ (_ * hStd E n (e P) (a • y.1)) = a • redP _ _
        rw [LinearMap.map_smul_of_tower, mul_smul_comm, ← hr, quot_smul_def]
        exact redP_osmul a (IntAt.coe _ _) }
  have hψ : ∀ (y : d.Lsh) (P : ST),
      ψ y P = redP (conjPrime₂ P.1) (algebraMap (𝓞 E) E (t P) * hStd E n (e P) y.1) := fun _ _ => rfl

  have hdec : ∀ x ∈ d.N, ∃ c : ST → 𝓞 E, x - ∑ P, c P • e P ∈ d.L := by
    intro x hx
    choose c hcx using fun P : ST => Ideal.Quotient.mk_surjective (d.f P x)
    refine ⟨c, ?_⟩
    have hs : ∑ P, c P • e P ∈ d.N := Submodule.sum_mem _ fun P _ => Submodule.smul_mem _ _ (h1 P)
    rw [hd.mem_L]
    refine ⟨Submodule.sub_mem _ hx hs, fun Q => ?_⟩
    have e1 : x - ∑ P, c P • e P = x + (-1 : 𝓞 E) • ∑ P, c P • e P := by
      rw [neg_smul, one_smul, sub_eq_add_neg]
    rw [e1, hd.f_add Q x (le_locP _ _ hx) _ (le_locP _ _ (Submodule.smul_mem _ _ hs)),
      hd.f_smul Q _ _ (le_locP _ _ hs), hd.f_sum_dualBasis h1 h2 h3, hcx]
    simp

  have hmemN : ∀ y ∈ d.Lsh, (∀ P : ST, hStd E n (e P) y ∈ (1 : Submodule (𝓞 E) E)) → y ∈ d.N := by
    intro y hy H
    rw [← hdN, mem_dual]
    intro x hx
    obtain ⟨c, hcx⟩ := hdec x hx
    have e1 : x = (x - ∑ P, c P • e P) + ∑ P, c P • e P := by abel
    rw [e1, map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply]
    refine Submodule.add_mem _ ((mem_dual _ y).1 hy _ hcx) (Submodule.sum_mem _ fun P _ => ?_)
    rw [hStd_osmul_left, LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ _ (H P)
  have hker1 : ∀ (y : d.Lsh) (P : ST), ψ y P = 0 → hStd E n (e P) y.1 ∈ (1 : Submodule (𝓞 E) E) := by
    intro y P h0
    obtain ⟨r, hr⟩ := hint P y.1 y.2
    rw [hψ, ← hr, reduction_coe, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact Submodule.mem_one.2 (inv_integral (conjPrime₂ P.1) (ht P) (ht2 P) (hinv P y.1 y.2) h0 hr.symm)
  have hψN : ∀ (y : d.Lsh), y.1 ∈ d.N → ψ y = 0 := by
    intro y hy
    funext P
    have h4 : hStd E n (e P) y.1 ∈ (1 : Submodule (𝓞 E) E) := by
      rw [← hdN] at hy
      exact (mem_dual _ _).1 hy _ (h1 P)
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 h4
    rw [hψ, ← hr, ← map_mul, reduction_coe]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (ht P))

  have hψbasis : ∀ P : ST, ∃ y : d.Lsh, ψ y P = 1 ∧ ∀ Q, Q ≠ P → ψ y Q = 0 := by
    intro P
    have hBlat : Submodule.IsLattice E (d.kerAt P) := by
      obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.1.ne_bot
      exact lattice_of_smul hd.lat hd.lat (fun x hx => ((hd.mem_kerAt P x).1 hx).1) hp0
        fun x hx => hd.smul_mem_kerAt P hp hx
    have hnot : ¬ dual (hStd E n) (d.kerAt P) ≤ d.N := by
      intro hle'
      have := dual_anti hle'
      rw [hdN, dual_dual hBlat] at this
      have h5 := ((hd.mem_kerAt P _).1 (this (h1 P))).2
      rw [h2] at h5
      exact one_ne_zero h5
    obtain ⟨y, hy, hyN⟩ := SetLike.not_le_iff_exists.1 hnot
    have hLB : d.L ≤ d.kerAt P := fun x hx =>
      (hd.mem_kerAt P x).2 ⟨((hd.mem_L x).1 hx).1, ((hd.mem_L x).1 hx).2 P⟩
    have hyL : y ∈ d.Lsh := dual_anti hLB hy
    have hQ0 : ∀ Q, Q ≠ P → hStd E n (e Q) y ∈ (1 : Submodule (𝓞 E) E) := fun Q hQ =>
      (mem_dual _ y).1 hy _ ((hd.mem_kerAt P _).2 ⟨h1 Q, h3 Q P (Ne.symm hQ)⟩)
    have hP0 : ψ ⟨y, hyL⟩ P ≠ 0 := by
      intro h0
      apply hyN
      refine hmemN y hyL fun Q => ?_
      by_cases hQ : Q = P
      · subst hQ
        exact hker1 ⟨y, hyL⟩ Q h0
      · exact hQ0 Q hQ
    have := (conjPrime₂ P.1).isMaximal
    obtain ⟨b, hb⟩ := Ideal.Quotient.exists_inv hP0
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨s • ⟨y, hyL⟩, ?_, fun Q hQ => ?_⟩
    · rw [map_smul, Pi.smul_apply, quot_smul_def, mul_comm, hb]
    · obtain ⟨r, hr⟩ := Submodule.mem_one.1 (hQ0 Q hQ)
      rw [map_smul, Pi.smul_apply, hψ]
      change s • redP _ (_ * hStd E n (e Q) y) = 0
      rw [← hr, ← map_mul, reduction_coe, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (ht Q)),
        smul_zero]
  choose yb hyb1 hyb2 using hψbasis
  have hψsurj : Function.Surjective ψ := by
    intro c
    choose r hr using fun P : ST => Ideal.Quotient.mk_surjective (c P)
    refine ⟨∑ P, r P • yb P, ?_⟩
    funext Q
    rw [map_sum, Finset.sum_apply, Finset.sum_eq_single Q]
    · rw [map_smul, Pi.smul_apply, hyb1, quot_smul_def, mul_one, hr]
    · intro P _ hP
      rw [map_smul, Pi.smul_apply, hyb2 P Q hP.symm, smul_zero]
    · intro h
      exact absurd (Finset.mem_univ Q) h

  let φ : d.Lsh →ₗ[𝓞 E] (∀ P : ST, 𝓞 E ⧸ P.1.asIdeal) :=
    LinearMap.pi fun P => hd.fLin P d.Lsh (hle P)
  have hφ : ∀ (y : d.Lsh) (P : ST), φ y P = d.f P y.1 := fun _ _ => rfl
  let Θ := φ.prod ψ
  have hΘker : LinearMap.ker Θ = d.L.submoduleOf d.Lsh := by
    ext y
    rw [LinearMap.mem_ker]
    change Θ y = 0 ↔ y.1 ∈ d.L
    constructor
    · intro h0
      have h01 : φ y = 0 := congrArg Prod.fst h0
      have h02 : ψ y = 0 := congrArg Prod.snd h0
      rw [hd.mem_L]
      refine ⟨hmemN y.1 y.2 fun P => hker1 y P (congrFun h02 P), fun P => ?_⟩
      rw [← hφ, h01]
      rfl
    · intro hy
      obtain ⟨hy1, hy2⟩ := (hd.mem_L _).1 hy
      refine Prod.ext ?_ (hψN y hy1)
      funext P
      exact hy2 P
  have hΘsurj : Function.Surjective Θ := by
    rintro ⟨c, c'⟩
    obtain ⟨y1, hy1⟩ := hψsurj c'
    choose r hr using fun P : ST => Ideal.Quotient.mk_surjective (c P - φ y1 P)
    have hs : ∑ P, r P • e P ∈ d.N := Submodule.sum_mem _ fun P _ => Submodule.smul_mem _ _ (h1 P)
    let y2 : d.Lsh := ⟨∑ P, r P • e P, hd.N_le_Lsh hs⟩
    have hφ2 : ∀ Q, φ y2 Q = Ideal.Quotient.mk Q.1.asIdeal (r Q) := fun Q =>
      (hφ y2 Q).trans (hd.f_sum_dualBasis h1 h2 h3 r Q)
    have hψ2 : ψ y2 = 0 := hψN y2 hs
    refine ⟨y1 + y2, Prod.ext ?_ ?_⟩
    · funext Q
      change φ (y1 + y2) Q = c Q
      rw [map_add, Pi.add_apply, hφ2, hr]
      abel
    · change ψ (y1 + y2) = c'
      rw [map_add, hψ2, add_zero, hy1]
  exact ⟨(Submodule.quotEquivOfEq _ _ hΘker.symm).trans (Θ.quotKerEquivOfSurjective hΘsurj)⟩
end Deco.Ok
end Formalism.L2.Col
