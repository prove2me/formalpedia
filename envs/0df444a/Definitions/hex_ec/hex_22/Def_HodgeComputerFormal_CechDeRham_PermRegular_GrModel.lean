-- Prove2me | Definitions.hex_ec.hex_22.Def_HodgeComputerFormal_CechDeRham_PermRegular_GrModel
-- name    : HodgeComputerFormal_CechDeRham_PermRegular_GrModel
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:04:06.886697+00:00
-- url     : https://prove2.me/theorems/ec2244d6-3bf7-5d00-8cfc-e6f9325c5bea
-- title:
--   ## Explicit Derivative Formula for `mkFrac t a α • locDeRhamBasis t b univ p s` -/
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_PermRegular_GrModel` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/PermRegular.lean

import Definitions.hex_14.hex_4d.Def_HodgeComputerFormal_CechDeRham_PermRegular_PoleFilt
import Definitions.hex_10.hex_0e.Def_HodgeComputerFormal_CechDeRham_PermRegular_Cartan

set_option autoImplicit false

noncomputable section

open scoped TensorProduct BigOperators

namespace HodgeComputer.CechDeRham

universe u v

section PermRegularGrModel

variable {K : Type u} [Field K]
variable {A : Type u} [CommRing A] [Algebra K A]

def localDeRhamEquiv {c : ℕ} (t : Fin c → A) {I : Type*} [LinearOrder I]
    (b : Module.Basis I A (KaehlerDifferential K A)) (p : ℕ) :
    localDeRhamObj K A t p ≃ₗ[K] (Set.powersetCard I p →₀ localCohomMod A t) := by
  let qMod : LocFull A t →ₗ[K] localCohomMod A t :=
    (Submodule.mkQ (localCohomSub A t)).restrictScalars K
  let coordMap : deRhamModule K (LocFull A t) p →ₗ[K] (Set.powersetCard I p →₀ localCohomMod A t) :=
    (Finsupp.mapRange.linearMap qMod).comp ((locDeRhamBasis t b Finset.univ p).repr.toLinearMap.restrictScalars K)
  have hker : LinearMap.ker coordMap = localDeRhamSub K A t p := by
    ext ω
    rw [LinearMap.mem_ker]
    have hiff : coordMap ω = 0 ↔
        ∀ s : Set.powersetCard I p, (locDeRhamBasis t b Finset.univ p).repr ω s ∈ localCohomSub A t := by
      rw [Finsupp.ext_iff]
      refine forall_congr' fun s => ?_
      change Submodule.Quotient.mk ((locDeRhamBasis t b Finset.univ p).repr ω s) = 0 ↔ _
      exact Submodule.Quotient.mk_eq_zero (localCohomSub A t)
    rw [hiff]
    constructor
    · intro hall
      rw [← basis_sum_support_repr (locDeRhamBasis t b Finset.univ p) ω]
      refine Submodule.sum_mem _ fun s _ => ?_
      have hs : (locDeRhamBasis t b Finset.univ p).repr ω s ∈ localCohomSub A t := hall s
      have hsup : localCohomSub A t =
          (Finset.univ : Finset (Fin c)).sup (fun i =>
            LinearMap.range (locSubMap t (Finset.subset_univ (Finset.univ.erase i))).toLinearMap) := by
        simp [localCohomSub, Finset.sup_eq_iSup]
      rw [hsup] at hs
      have hlift : ∀ (F : Finset (Fin c)) (r : LocFull A t),
          r ∈ F.sup (fun i =>
            LinearMap.range (locSubMap t (Finset.subset_univ (Finset.univ.erase i))).toLinearMap) →
          r • locDeRhamBasis t b Finset.univ p s ∈ localDeRhamSub K A t p := by
        intro F
        induction F using Finset.induction_on with
        | empty =>
          intro r hr; simp only [Finset.sup_empty, Submodule.mem_bot] at hr
          rw [hr, zero_smul]; exact Submodule.zero_mem _
        | insert i₀ F' hi₀ ih =>
          intro r hr
          rw [Finset.sup_insert, Submodule.mem_sup] at hr
          obtain ⟨u, ⟨y, hy⟩, v, hv, rfl⟩ := hr
          rw [add_smul]
          refine Submodule.add_mem _ ?_ (ih v hv)
          change locSubMap t (Finset.subset_univ (Finset.univ.erase i₀)) y = u at hy
          rw [← hy]
          have hmem : deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase i₀))) p
              (y • locDeRhamBasis t b (Finset.univ.erase i₀) p s) =
              locSubMap t (Finset.subset_univ (Finset.univ.erase i₀)) y • locDeRhamBasis t b Finset.univ p s := by
            rw [deRhamMap_smul, locDeRhamBasis_map_eq]; rfl
          rw [← hmem]
          exact le_iSup
            (fun j : Fin c =>
              LinearMap.range (deRhamMap (locSubMapK (K := K) t (Finset.subset_univ (Finset.univ.erase j))) p))
            i₀ ⟨y • locDeRhamBasis t b (Finset.univ.erase i₀) p s, rfl⟩
      exact hlift Finset.univ _ hs
    · intro hω
      let S : Submodule K (deRhamModule K (LocFull A t) p) :=
        { carrier := { z | ∀ s, (locDeRhamBasis t b Finset.univ p).repr z s ∈ localCohomSub A t }
          add_mem' := fun hu hv s => by
            rw [map_add, Finsupp.add_apply]; exact Submodule.add_mem _ (hu s) (hv s)
          zero_mem' := fun s => by simp
          smul_mem' := fun k z hz s => by
            rw [← algebraMap_smul (LocFull A t) k, map_smul, Finsupp.smul_apply,
                algebraMap_smul, ← algebraMap_smul A k]
            exact Submodule.smul_mem _ (algebraMap K A k) (hz s) }
      have hle : localDeRhamSub K A t p ≤ S := by
        refine iSup_le fun i => ?_
        rintro _ ⟨η, rfl⟩ s
        rw [locDeRhamBasis_repr_deRhamMap]
        exact le_iSup
          (fun j : Fin c => LinearMap.range (locSubMap t (Finset.subset_univ (Finset.univ.erase j))).toLinearMap)
          i ⟨(locDeRhamBasis t b (Finset.univ.erase i) p).repr η s, rfl⟩
      exact hle hω
  have hsurj : Function.Surjective coordMap := by
    have hqSurj : Function.Surjective qMod := Submodule.Quotient.mk_surjective (localCohomSub A t)
    have hmapSurj : Function.Surjective (Finsupp.mapRange.linearMap (α := Set.powersetCard I p) qMod) :=
      Finsupp.mapRange_surjective _ (map_zero qMod) hqSurj
    exact hmapSurj.comp (locDeRhamBasis t b Finset.univ p).repr.surjective
  let qf : localDeRhamObj K A t p →ₗ[K] (Set.powersetCard I p →₀ localCohomMod A t) :=
    Submodule.liftQ (localDeRhamSub K A t p) coordMap (by rw [← hker])
  refine LinearEquiv.ofBijective qf ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]
  · intro y
    obtain ⟨ω, rfl⟩ := hsurj y
    exact ⟨Submodule.Quotient.mk ω, rfl⟩

lemma localDeRhamEquiv_mk {c : ℕ} (t : Fin c → A) {I : Type*} [LinearOrder I]
    (b : Module.Basis I A (KaehlerDifferential K A)) (p : ℕ)
    (ω : deRhamModule K (LocFull A t) p) (s : Set.powersetCard I p) :
    localDeRhamEquiv t b p (Submodule.Quotient.mk ω) s =
      Submodule.Quotient.mk ((locDeRhamBasis t b Finset.univ p).repr ω s) := by
  simp only [localDeRhamEquiv]
  rfl

lemma localDeRhamEquiv_mk_smul_basis {c : ℕ} (t : Fin c → A) {I : Type*} [LinearOrder I]
    (b : Module.Basis I A (KaehlerDifferential K A)) (p : ℕ)
    (r : LocFull A t) (s : Set.powersetCard I p) :
    localDeRhamEquiv t b p (Submodule.Quotient.mk (r • locDeRhamBasis t b Finset.univ p s)) =
      Finsupp.single s (Submodule.Quotient.mk r) := by
  ext s'
  rw [localDeRhamEquiv_mk, map_smul, Module.Basis.repr_self, Finsupp.smul_apply]
  by_cases h : s = s'
  · subst h; simp
  · simp [h]

/-- Filtration `filtK t b N p ≤ localDeRhamObj K A t p`: coordinates lie in `poleFilt A t (N + p)`. -/
def filtK {c : ℕ} (t : Fin c → A) {I : Type*} [LinearOrder I]
    (b : Module.Basis I A (KaehlerDifferential K A)) (N : ℤ) (p : ℕ) :
    Submodule K (localDeRhamObj K A t p) where
  carrier := { x | ∀ s : Set.powersetCard I p, localDeRhamEquiv t b p x s ∈ poleFilt A t (N + p) }
  add_mem' hx hy s := by rw [map_add, Finsupp.add_apply]; exact Submodule.add_mem _ (hx s) (hy s)
  zero_mem' s := by rw [map_zero, Finsupp.zero_apply]; exact Submodule.zero_mem _
  smul_mem' k x hx s := by
    rw [map_smul, Finsupp.smul_apply, ← algebraMap_smul A k]
    exact Submodule.smul_mem _ (algebraMap K A k) (hx s)

lemma filtK_mono {c : ℕ} (t : Fin c → A) {I : Type*} [LinearOrder I]
    (b : Module.Basis I A (KaehlerDifferential K A)) {N₁ N₂ : ℤ} (h : N₁ ≤ N₂) (p : ℕ) :
    filtK t b N₁ p ≤ filtK t b N₂ p :=
  fun _ hx s => poleFilt_mono t (by omega) (hx s)

lemma filtK_exhaustive {c : ℕ} (t : Fin c → A) {I : Type*} [LinearOrder I]
    (b : Module.Basis I A (KaehlerDifferential K A)) (p : ℕ) (x : localDeRhamObj K A t p) :
    ∃ N : ℕ, x ∈ filtK t b (Int.ofNat N) p := by
  have hmem : ∀ s ∈ (localDeRhamEquiv t b p x).support,
      ∃ m : ℕ, localDeRhamEquiv t b p x s ∈ poleFilt A t (Int.ofNat m) :=
    fun s _ => poleFilt_exhaustive t _
  choose mfun hmfun using hmem
  let N : ℕ := (localDeRhamEquiv t b p x).support.attach.sup fun s => mfun s.1 s.2
  refine ⟨N, fun s => ?_⟩
  by_cases hs : s ∈ (localDeRhamEquiv t b p x).support
  · have hle : mfun s hs ≤ N :=
      Finset.le_sup (f := fun u : {u // u ∈ (localDeRhamEquiv t b p x).support} => mfun u.1 u.2)
        (Finset.mem_attach _ ⟨s, hs⟩)
    exact poleFilt_mono t (by change (mfun s hs : ℤ) ≤ (N : ℤ) + (p : ℤ); omega) (hmfun s hs)
  · rw [Finsupp.notMem_support_iff.mp hs]
    exact Submodule.zero_mem _

lemma filtK_bot_of_lt {c : ℕ} (t : Fin c → A) {I : Type*} [LinearOrder I]
    (b : Module.Basis I A (KaehlerDifferential K A)) {N : ℤ} {p : ℕ} (h : N + p < 0) :
    filtK t b N p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply (localDeRhamEquiv t b p).injective
  rw [map_zero]
  ext s
  have hs := hx s
  cases hn : N + (p : ℤ) with
  | ofNat m =>
    rw [hn] at h
    exact absurd h (by change ¬ ((m : ℤ) < 0); omega)
  | negSucc k =>
    rw [hn, poleFilt, Submodule.mem_bot] at hs
    exact hs

/-! ### Explicit Derivative Formula for `mkFrac t a α • locDeRhamBasis t b univ p s` -/

lemma kaehlerD_invT {c : ℕ} (t : Fin c → A) (i : Fin c) :
    KaehlerDifferential.D K (LocFull A t) (invT t i) =
      -(invT t i ^ 2) • KaehlerDifferential.D K (LocFull A t) (algebraMap A (LocFull A t) (t i)) := by
  have h1 : KaehlerDifferential.D K (LocFull A t) (algebraMap A (LocFull A t) (t i) * invT t i) = 0 := by
    rw [algebraMap_mul_invT, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz] at h1
  have h2 := congrArg (invT t i • ·) h1
  rw [smul_add, smul_zero, smul_smul, smul_smul, invT_mul_algebraMap, one_smul,
      ← sq] at h2
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h2

lemma kaehlerD_invT_pow {c : ℕ} (t : Fin c → A) (i : Fin c) (m : ℕ) :
    KaehlerDifferential.D K (LocFull A t) (invT t i ^ (m + 1)) =
      -(((m + 1 : ℕ) : K) • (invT t i ^ (m + 2)) •
          KaehlerDifferential.D K (LocFull A t) (algebraMap A (LocFull A t) (t i))) := by
  rw [Derivation.leibniz_pow, Nat.add_sub_cancel, kaehlerD_invT, neg_smul, smul_neg, smul_neg,
      smul_smul, ← pow_add, ← Nat.cast_smul_eq_nsmul K]

lemma kaehlerD_prod_invT {c : ℕ} (t : Fin c → A) (α : Fin c → ℕ) :
    KaehlerDifferential.D K (LocFull A t) (∏ i : Fin c, invT t i ^ (α i + 1)) =
      -∑ i : Fin c, ((α i + 1 : ℕ) : K) • mkFrac t 1 (Function.update α i (α i + 1)) •
          KaehlerDifferential.D K (LocFull A t) (algebraMap A (LocFull A t) (t i)) := by
  have hprod : ∀ (S : Finset (Fin c)),
      KaehlerDifferential.D K (LocFull A t) (∏ i ∈ S, invT t i ^ (α i + 1)) =
        ∑ i ∈ S, (∏ j ∈ S.erase i, invT t j ^ (α j + 1)) •
          KaehlerDifferential.D K (LocFull A t) (invT t i ^ (α i + 1)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S' ha ih =>
      rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.smul_sum,
          Finset.sum_insert ha, Finset.erase_insert ha, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hja : j ≠ a := fun h => ha (h ▸ hj)
      rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h)),
          smul_smul]
  rw [hprod Finset.univ, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [kaehlerD_invT_pow, smul_neg, smul_comm _ (((α i + 1 : ℕ) : K)), smul_smul]
  congr 2
  unfold mkFrac
  rw [map_one, one_mul, ← Finset.mul_prod_erase Finset.univ
      (fun j => invT t j ^ (Function.update α i (α i + 1) j + 1)) (Finset.mem_univ i),
      Function.update_self, mul_comm]
  congr 1
  refine congrArg (invT t i ^ (α i + 2) * ·) ?_
  exact Finset.prod_congr rfl fun j hj =>
    (congrArg (fun n => invT t j ^ (n + 1)) (Function.update_of_ne (Finset.ne_of_mem_erase hj) (α i + 1) α)).symm

private lemma mkQ_sub_neg_sum {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (S : Submodule R M) {ι : Type*} [Fintype ι] (c : ι → R) (x : M) (f : ι → M) (y z : M)
    (h : x + ∑ i, c i • f i = y + z) :
    (Submodule.Quotient.mk x : M ⧸ S) - (- ∑ i, c i • (Submodule.Quotient.mk (f i) : M ⧸ S)) =
      Submodule.Quotient.mk y + Submodule.Quotient.mk z := by
  rw [sub_neg_eq_add]
  have hsum : (∑ i, c i • (Submodule.Quotient.mk (f i) : M ⧸ S)) =
      Submodule.Quotient.mk (∑ i, c i • f i) := by
    have hm := map_sum (Submodule.mkQ S) (fun i => c i • f i) Finset.univ
    simpa only [Submodule.mkQ_apply, Submodule.Quotient.mk_smul] using hm.symm
  rw [hsum, ← Submodule.Quotient.mk_add, h, Submodule.Quotient.mk_add]

private lemma deRhamDiff_smul_locBasis_eq {c : ℕ} (t : Fin c → A) {ι : Type*} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (p : ℕ) (a : A) (α : Fin c → ℕ) (s : Set.powersetCard (Fin c ⊕ ι) p) :
    deRhamDiff K (LocFull A t) p (mkFrac t a α • locDeRhamBasis t b Finset.univ p s) =
      ⟨ExteriorAlgebra.ι (LocFull A t) (KaehlerDifferential.D K (LocFull A t) (mkFrac t a α)) *
          (locDeRhamBasis t b Finset.univ p s).1, by
        have h1 : ExteriorAlgebra.ι (LocFull A t) (KaehlerDifferential.D K (LocFull A t) (mkFrac t a α)) ∈
            ⋀[LocFull A t]^1 (KaehlerDifferential K (LocFull A t)) := by simp
        have hm := SetLike.GradedMul.mul_mem h1 (locDeRhamBasis t b Finset.univ p s).2
        rwa [show 1 + p = p + 1 by omega] at hm⟩ +
      mkFrac t a α • deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) (p + 1)
        (deRhamDiff K A p (b.exteriorPower p s)) := by
  apply Subtype.ext
  rw [deRhamDiff_coe, SetLike.val_smul, Algebra.smul_def, deRhamTotalDiff_mul,
      deRhamTotalDiff_algebraMap, AlgHom.commutes]
  simp only [Submodule.coe_add, SetLike.val_smul, ← Algebra.smul_def]
  congr 2
  rw [locDeRhamBasis_apply, ← deRhamDiff_coe, ← deRhamMap_diff]

private lemma kaehlerD_mkFrac {c : ℕ} (t : Fin c → A) (a : A) (α : Fin c → ℕ) :
    KaehlerDifferential.D K (LocFull A t) (mkFrac t a α) =
      (∏ i : Fin c, invT t i ^ (α i + 1)) •
        KaehlerDifferential.D K (LocFull A t) (algebraMap A (LocFull A t) a) -
      ∑ i : Fin c, ((α i + 1 : ℕ) : K) • mkFrac t a (Function.update α i (α i + 1)) •
        KaehlerDifferential.D K (LocFull A t) (algebraMap A (LocFull A t) (t i)) := by
  unfold mkFrac
  rw [Derivation.leibniz, kaehlerD_prod_invT, smul_neg, sub_eq_add_neg, add_comm]
  congr 2
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm (algebraMap A (LocFull A t) a) (((α i + 1 : ℕ) : K)), smul_smul]
  congr 2
  unfold mkFrac
  rw [map_one, one_mul]

private lemma ι_kaehlerD_locBasis_eq {c : ℕ} (t : Fin c → A) {ι : Type*} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K A (t i))
    (p : ℕ) (s : Set.powersetCard (Fin c ⊕ ι) p) (i : Fin c) :
    (⟨ExteriorAlgebra.ι (LocFull A t)
        (KaehlerDifferential.D K (LocFull A t) (algebraMap A (LocFull A t) (t i))) *
          (locDeRhamBasis t b Finset.univ p s).1, by
        have h1 : ExteriorAlgebra.ι (LocFull A t)
            (KaehlerDifferential.D K (LocFull A t) (algebraMap A (LocFull A t) (t i))) ∈
            ⋀[LocFull A t]^1 (KaehlerDifferential K (LocFull A t)) := by simp
        have hm := SetLike.GradedMul.mul_mem h1 (locDeRhamBasis t b Finset.univ p s).2
        rwa [show 1 + p = p + 1 by omega] at hm⟩ : deRhamModule K (LocFull A t) (p + 1)) =
    deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) (p + 1)
      (extWedge (b (Sum.inl i)) p (b.exteriorPower p s)) := by
  let iA : A →ₐ[K] LocFull A t := IsScalarTower.toAlgHom K A (LocFull A t)
  apply Subtype.ext
  change ExteriorAlgebra.ι (LocFull A t)
      (KaehlerDifferential.D K (LocFull A t) (algebraMap A (LocFull A t) (t i))) *
      (locDeRhamBasis t b Finset.univ p s).1 =
    (deRhamMap iA (p + 1) (extWedge (b (Sum.inl i)) p (b.exteriorPower p s))).1
  rw [locDeRhamBasis_apply, deRhamMap_coe]
  change ExteriorAlgebra.ι (LocFull A t) (KaehlerDifferential.D K (LocFull A t) (iA (t i))) *
      deRhamAlgMap iA (b.exteriorPower p s).1 =
    deRhamAlgMap iA (ExteriorAlgebra.ι A (b (Sum.inl i)) * (b.exteriorPower p s).1)
  rw [map_mul, deRhamAlgMap_ι, hb i, kaehlerMap_D]

private lemma mk_mkFrac_smul_deRhamMap_mem_filtK {c : ℕ} (t : Fin c → A) {ι : Type*}
    [LinearOrder (Fin c ⊕ ι)] (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (p : ℕ) (α : Fin c → ℕ) (c₀ : A) (η : deRhamModule K A (p + 1)) :
    (Submodule.Quotient.mk (mkFrac t c₀ α •
        deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) (p + 1) η) :
        localDeRhamObj K A t (p + 1)) ∈
      filtK t b (Int.ofNat (multiDeg α) - (p + 1)) (p + 1) := by
  intro s'
  have hdeg : Int.ofNat (multiDeg α) - (p + 1 : ℤ) + ((p + 1 : ℕ) : ℤ) = Int.ofNat (multiDeg α) := by
    change (multiDeg α : ℤ) - ((p : ℤ) + 1) + ((p : ℤ) + 1) = (multiDeg α : ℤ); omega
  rw [hdeg, localDeRhamEquiv_mk, map_smul, Finsupp.smul_apply,
      locDeRhamBasis_repr_deRhamMap_base, smul_eq_mul, mul_comm, ← Algebra.smul_def, mkFrac_smul]
  exact mkMod_mem_poleFilt t _ α (le_refl _)

private lemma deRhamDiff_smul_locBasis_raw {c : ℕ} (t : Fin c → A) {ι : Type*} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K A (t i))
    (p : ℕ) (a : A) (α : Fin c → ℕ) (s : Set.powersetCard (Fin c ⊕ ι) p) :
    deRhamDiff K (LocFull A t) p (mkFrac t a α • locDeRhamBasis t b Finset.univ p s) +
      ∑ i : Fin c, ((α i + 1 : ℕ) : K) •
        (mkFrac t a (Function.update α i (α i + 1)) •
          deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) (p + 1)
            (extWedge (b (Sum.inl i)) p (b.exteriorPower p s))) =
      mkFrac t 1 α • deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) (p + 1)
        (extWedge (KaehlerDifferential.D K A a) p (b.exteriorPower p s)) +
      mkFrac t a α • deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) (p + 1)
        (deRhamDiff K A p (b.exteriorPower p s)) := by
  let iA : A →ₐ[K] LocFull A t := IsScalarTower.toAlgHom K A (LocFull A t)
  apply Subtype.ext
  rw [deRhamDiff_smul_locBasis_eq t b p a α s]
  simp only [Submodule.coe_add, Submodule.coe_sum, SetLike.val_smul]
  rw [kaehlerD_mkFrac t a α, map_sub, map_smul, sub_mul]
  have hterm_eq :
      (ExteriorAlgebra.ι (LocFull A t) (∑ i : Fin c, ((α i + 1 : ℕ) : K) •
          mkFrac t a (Function.update α i (α i + 1)) •
          KaehlerDifferential.D K (LocFull A t) (algebraMap A (LocFull A t) (t i))) *
        (locDeRhamBasis t b Finset.univ p s).1) =
      ∑ i : Fin c, ((α i + 1 : ℕ) : K) • mkFrac t a (Function.update α i (α i + 1)) •
        (deRhamMap iA (p + 1) (extWedge (b (Sum.inl i)) p (b.exteriorPower p s))).1 := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← algebraMap_smul (LocFull A t) (((α i + 1 : ℕ) : K)), map_smul, map_smul,
        smul_mul_assoc, smul_mul_assoc, algebraMap_smul]
    congr 2
    exact congrArg Subtype.val (ι_kaehlerD_locBasis_eq t b hb p s i)
  simp_rw [Submodule.coe_smul_of_tower]
  rw [hterm_eq, add_right_comm, sub_add_cancel]
  congr 1
  rw [smul_mul_assoc, locDeRhamBasis_apply, deRhamMap_coe]
  change (∏ i : Fin c, invT t i ^ (α i + 1)) •
      (ExteriorAlgebra.ι (LocFull A t) (KaehlerDifferential.D K (LocFull A t) (iA a)) *
        deRhamAlgMap iA (b.exteriorPower p s).1) =
    mkFrac t 1 α • deRhamAlgMap iA (ExteriorAlgebra.ι A (KaehlerDifferential.D K A a) * (b.exteriorPower p s).1)
  rw [map_mul, deRhamAlgMap_ι, kaehlerMap_D]
  unfold mkFrac; rw [map_one, one_mul]

lemma deRhamDiff_smul_locBasis_mod {c : ℕ} (t : Fin c → A) {ι : Type*} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i : Fin c, b (Sum.inl i) = KaehlerDifferential.D K A (t i))
    (p : ℕ) (a : A) (α : Fin c → ℕ) (s : Set.powersetCard (Fin c ⊕ ι) p) :
    localDeRhamD (K := K) t p
        (Submodule.Quotient.mk (mkFrac t a α • locDeRhamBasis t b Finset.univ p s)) -
      (- ∑ i : Fin c, ((α i + 1 : ℕ) : K) •
          Submodule.Quotient.mk
            (mkFrac t a (Function.update α i (α i + 1)) •
              deRhamMap (IsScalarTower.toAlgHom K A (LocFull A t)) (p + 1)
                (extWedge (b (Sum.inl i)) p (b.exteriorPower p s)))) ∈
      filtK t b (Int.ofNat (multiDeg α) - (p + 1)) (p + 1) := by
  let iA : A →ₐ[K] LocFull A t := IsScalarTower.toAlgHom K A (LocFull A t)
  have hdiff_eq :
      localDeRhamD (K := K) t p
          (Submodule.Quotient.mk (mkFrac t a α • locDeRhamBasis t b Finset.univ p s)) -
        (- ∑ i : Fin c, ((α i + 1 : ℕ) : K) •
            Submodule.Quotient.mk
              (mkFrac t a (Function.update α i (α i + 1)) •
                deRhamMap iA (p + 1) (extWedge (b (Sum.inl i)) p (b.exteriorPower p s)))) =
      Submodule.Quotient.mk (mkFrac t 1 α • deRhamMap iA (p + 1)
          (extWedge (KaehlerDifferential.D K A a) p (b.exteriorPower p s))) +
      Submodule.Quotient.mk (mkFrac t a α • deRhamMap iA (p + 1)
          (deRhamDiff K A p (b.exteriorPower p s))) := by
    change (Submodule.Quotient.mk (deRhamDiff K (LocFull A t) p
          (mkFrac t a α • locDeRhamBasis t b Finset.univ p s)) : localDeRhamObj K A t (p + 1)) -
        (- ∑ i : Fin c, ((α i + 1 : ℕ) : K) • (Submodule.Quotient.mk _ : localDeRhamObj K A t (p + 1))) = _
    exact mkQ_sub_neg_sum (localDeRhamSub K A t (p + 1))
      (fun i : Fin c => ((α i + 1 : ℕ) : K)) _ _ _ _
      (deRhamDiff_smul_locBasis_raw t b hb p a α s)
  rw [hdiff_eq]
  exact Submodule.add_mem _ (mk_mkFrac_smul_deRhamMap_mem_filtK t b p α 1 _)
    (mk_mkFrac_smul_deRhamMap_mem_filtK t b p α a _)

/-! ### Associated Graded Model `GrForm`, Graded Differential `grD`, & Cartan Homotopy `grH` -/

/-- Model for `Gr_N K^p` at pole degree `M = N + p`: functions
`MultiIdx c M → (Set.powersetCard (Fin c ⊕ ι) p →₀ (A ⧸ seqIdeal t))`. -/
abbrev GrForm (A : Type u) [CommRing A] {c : ℕ} (t : Fin c → A) (ι : Type v) (M p : ℕ) :
    Type (max u v) :=
  MultiIdx c M → (Set.powersetCard (Fin c ⊕ ι) p →₀ (A ⧸ seqIdeal t))

/-- Increment coordinate `i` of `α : MultiIdx c M` by `1`. -/
def incIdx {c M : ℕ} (i : Fin c) (α : MultiIdx c M) : MultiIdx c (M + 1) :=
  ⟨Function.update α.1 i (α.1 i + 1), by
    have hα := α.2
    unfold multiDeg at hα ⊢
    rw [← Finset.add_sum_erase Finset.univ (Function.update α.1 i (α.1 i + 1)) (Finset.mem_univ i),
        Function.update_self]
    rw [← Finset.add_sum_erase Finset.univ α.1 (Finset.mem_univ i)] at hα
    have hs : ∑ j ∈ Finset.univ.erase i, Function.update α.1 i (α.1 i + 1) j =
        ∑ j ∈ Finset.univ.erase i, α.1 j :=
      Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [hs]; omega⟩

/-- Decrement coordinate `i` of `β : MultiIdx c (M + 1)` by `1` when `0 < β.1 i`. -/
def decIdx {c M : ℕ} (i : Fin c) (β : MultiIdx c (M + 1)) (h : 0 < β.1 i) : MultiIdx c M :=
  ⟨Function.update β.1 i (β.1 i - 1), by
    have hβ := β.2
    unfold multiDeg at hβ ⊢
    rw [← Finset.add_sum_erase Finset.univ (Function.update β.1 i (β.1 i - 1)) (Finset.mem_univ i),
        Function.update_self]
    rw [← Finset.add_sum_erase Finset.univ β.1 (Finset.mem_univ i)] at hβ
    have hs : ∑ j ∈ Finset.univ.erase i, Function.update β.1 i (β.1 i - 1) j =
        ∑ j ∈ Finset.univ.erase i, β.1 j :=
      Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [hs]; omega⟩

lemma decIdx_incIdx_self {c M : ℕ} (i : Fin c) (α : MultiIdx c M) (h : 0 < (incIdx i α).1 i) :
    decIdx i (incIdx i α) h = α := by
  apply Subtype.ext; funext j
  by_cases hj : j = i
  · subst hj; simp [decIdx, incIdx]
  · simp [decIdx, incIdx]

lemma incIdx_decIdx_self {c M : ℕ} (i : Fin c) (β : MultiIdx c (M + 1)) (h : 0 < β.1 i) :
    incIdx i (decIdx i β h) = β := by
  apply Subtype.ext; funext j
  by_cases hj : j = i
  · subst hj; simp only [incIdx, decIdx, Function.update_self]; omega
  · simp [incIdx, decIdx, hj]

lemma decIdx_incIdx_comm {c M : ℕ} {i j : Fin c} (hij : i ≠ j) (α : MultiIdx c (M + 1))
    (h1 : 0 < (incIdx j α).1 i) (h2 : 0 < α.1 i) :
    decIdx i (incIdx j α) h1 = incIdx j (decIdx i α h2) := by
  apply Subtype.ext; funext k
  by_cases hki : k = i
  · subst hki; simp [decIdx, incIdx, hij]
  · by_cases hkj : k = j
    · subst hkj; simp [decIdx, incIdx, hki]
    · simp [decIdx, incIdx, hki, hkj]

/-- Graded differential `grD : GrForm M p →ₗ[K] GrForm (M + 1) (p + 1)` (equals `-d̄`). -/
def grD {c : ℕ} (t : Fin c → A) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A)) (M p : ℕ) :
    GrForm A t ι M p →ₗ[K] GrForm A t ι (M + 1) (p + 1) where
  toFun f β :=
    ∑ i : Fin c,
      if h : 0 < β.1 i then
        ((β.1 i : ℕ) : K) •
          (mapGr b (Q := A ⧸ seqIdeal t) (extWedge (b (Sum.inl i)) p) (f (decIdx i β h)))
      else 0
  map_add' f g := by
    funext β
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 < β.1 i
    · rw [dif_pos h, dif_pos h, dif_pos h, map_add, smul_add]
    · rw [dif_neg h, dif_neg h, dif_neg h, add_zero]
  map_smul' k f := by
    funext β
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 < β.1 i
    · rw [dif_pos h, dif_pos h, ← algebraMap_smul A k, map_smul, algebraMap_smul,
          smul_comm]
    · rw [dif_neg h, dif_neg h, smul_zero]

/-- Cartan homotopy `grH : GrForm (M + 1) (p + 1) →ₗ[K] GrForm M p`. -/
def grH {c : ℕ} (t : Fin c → A) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A)) (M p : ℕ) :
    GrForm A t ι (M + 1) (p + 1) →ₗ[K] GrForm A t ι M p where
  toFun g α :=
    ∑ i : Fin c,
      mapGr b (Q := A ⧸ seqIdeal t) (extContract (b.coord (Sum.inl i)) p) (g (incIdx i α))
  map_add' g₁ g₂ := by
    funext α
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' k g := by
    funext α
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, ← algebraMap_smul A k, map_smul]

/-- Number of `t`-indices `i : Fin c` with `Sum.inl i ∉ s` (always `≥ c - p ≥ 1` when `p < c`!). -/
def missingCount {c p : ℕ} {ι : Type v} (s : Set.powersetCard (Fin c ⊕ ι) p) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin c => Sum.inl i ∉ s).card

lemma missingCount_pos_of_lt {c p : ℕ} {ι : Type v} (hp : p < c)
    (s : Set.powersetCard (Fin c ⊕ ι) p) : 0 < missingCount s := by
  classical
  have hle : (Finset.univ.filter fun i : Fin c => Sum.inl i ∈ s).card ≤ p := by
    have hsub : (Finset.univ.filter fun i : Fin c => Sum.inl i ∈ s).image Sum.inl ⊆ s.1 := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact (Finset.mem_filter.mp hi).2
    calc (Finset.univ.filter fun i : Fin c => Sum.inl i ∈ s).card
        = ((Finset.univ.filter fun i : Fin c => Sum.inl i ∈ s).image Sum.inl).card :=
            (Finset.card_image_of_injective _ Sum.inl_injective).symm
      _ ≤ s.1.card := Finset.card_le_card hsub
      _ = p := s.2
  have htot : (Finset.univ.filter fun i : Fin c => Sum.inl i ∈ s).card +
      (Finset.univ.filter fun i : Fin c => Sum.inl i ∉ s).card = c := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin c, (if Sum.inl i ∈ s then 1 else 0) + (if Sum.inl i ∉ s then 1 else 0) = 1 :=
      fun i => by by_cases h : Sum.inl i ∈ s <;> simp [h]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  change 0 < (Finset.univ.filter fun i : Fin c => Sum.inl i ∉ s).card
  omega

/-- Diagonal eigenvalue operator `grEig M p f α s = (M + missingCount s) • f α s`. -/
def grEig {c : ℕ} (t : Fin c → A) {ι : Type v} (M p : ℕ) :
    GrForm A t ι M p →ₗ[K] GrForm A t ι M p where
  toFun f α := finsuppScale (K := K) (fun s => ((M + missingCount s : ℕ) : K)) (f α)
  map_add' f g := by funext α; exact map_add (finsuppScale (K := K) _) (f α) (g α)
  map_smul' k f := by funext α; exact map_smul (finsuppScale (K := K) _) k (f α)

/-- Inverse of `grEig M p` when `p < c` (over char-0 field `K`, `M + missingCount s ≥ 1`!). -/
def grEigInv {c : ℕ} (t : Fin c → A) {ι : Type v} (M p : ℕ) :
    GrForm A t ι M p →ₗ[K] GrForm A t ι M p where
  toFun f α := finsuppScale (K := K) (fun s => (((M + missingCount s : ℕ) : K)⁻¹)) (f α)
  map_add' f g := by funext α; exact map_add (finsuppScale (K := K) _) (f α) (g α)
  map_smul' k f := by funext α; exact map_smul (finsuppScale (K := K) _) k (f α)

lemma grEig_grEigInv [CharZero K] {c : ℕ} (t : Fin c → A) {ι : Type v} (M p : ℕ) (hp : p < c)
    (f : GrForm A t ι M p) :
    grEig (K := K) t M p (grEigInv (K := K) t M p f) = f := by
  funext α; ext s
  simp only [grEig, grEigInv, LinearMap.coe_mk, AddHom.coe_mk, finsuppScale_apply, smul_smul]
  have hpos : 0 < M + missingCount s := Nat.add_pos_right M (missingCount_pos_of_lt hp s)
  have hne : ((M + missingCount s : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  rw [mul_inv_cancel₀ hne, one_smul]

lemma grEigInv_grEig [CharZero K] {c : ℕ} (t : Fin c → A) {ι : Type v} (M p : ℕ) (hp : p < c)
    (f : GrForm A t ι M p) :
    grEigInv (K := K) t M p (grEig (K := K) t M p f) = f := by
  funext α; ext s
  simp only [grEig, grEigInv, LinearMap.coe_mk, AddHom.coe_mk, finsuppScale_apply, smul_smul]
  have hpos : 0 < M + missingCount s := Nat.add_pos_right M (missingCount_pos_of_lt hp s)
  have hne : ((M + missingCount s : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
  rw [inv_mul_cancel₀ hne, one_smul]

end PermRegularGrModel

/-- Bundled graded homotopy identities for `grD`, `grH`, and `grEig`. -/
structure PermRegularGrHBundle : Prop where
  grEig_comm_grD :
    ∀ {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A]
      {c : ℕ} (t : Fin c → A) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
      (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A)) (M p : ℕ)
      (f : GrForm A t ι M p),
      grEig (K := K) t (M + 1) (p + 1) (grD (K := K) t b M p f) =
        grD (K := K) t b M p (grEig (K := K) t M p f)
  grH_grD_zero_p :
    ∀ {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A]
      {c : ℕ} (t : Fin c → A) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
      (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A)) (M : ℕ)
      (f : GrForm A t ι M 0),
      grH (K := K) t b M 0 (grD (K := K) t b M 0 f) = grEig (K := K) t M 0 f
  grH_grD_zero_M :
    ∀ {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A]
      {c : ℕ} (t : Fin c → A) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
      (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A)) (p : ℕ)
      (f : GrForm A t ι 0 p),
      grH (K := K) t b 0 p (grD (K := K) t b 0 p f) = grEig (K := K) t 0 p f
  grH_grD_add_grD_grH :
    ∀ {K : Type u} [Field K] {A : Type u} [CommRing A] [Algebra K A]
      {c : ℕ} (t : Fin c → A) {ι : Type v} [LinearOrder (Fin c ⊕ ι)]
      (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A)) (M p : ℕ)
      (f : GrForm A t ι (M + 1) (p + 1)),
      grH (K := K) t b (M + 1) (p + 1) (grD (K := K) t b (M + 1) (p + 1) f) +
        grD (K := K) t b M p (grH (K := K) t b M p f) =
      grEig (K := K) t (M + 1) (p + 1) f

end HodgeComputer.CechDeRham


