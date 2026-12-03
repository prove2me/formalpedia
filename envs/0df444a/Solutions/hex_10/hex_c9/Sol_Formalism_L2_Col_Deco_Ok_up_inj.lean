-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.up_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:01:01.832293+00:00
-- url     : https://prove2.me/submissions/8c166883-3c51-4321-91d3-c3a1409d9a07

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_e3.hex_e6.Thm_Formalism_HermitianLatticesTheory_neighbourConstruct_mem_inv
import Theorems.hex_6e.hex_1c.Thm_Formalism_HermitianLatticesTheory_neighbourConstruct_mem_span
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco.Ok
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok) (P : ST) (hP : MoveHyp ST SG P) {q : 𝓞 E}
    (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2) {x x' : Sp E n} (hx : x ∈ d.N)
    (hx' : x' ∈ d.N) (hfx : d.f P x = 1) (hfx' : d.f P x' = 1) (h : d.up P q x = d.up P q x') :
    x - x' ∈ P.1.asIdeal • d.N := by
  have hN : upN P.1.asIdeal d.N x = upN P.1.asIdeal d.N x' := congrArg Deco.N h
  obtain ⟨-, -, -, h4, -⟩ := upN_spec hd.lat hd.uni P.1 hP.ne hx'
  obtain ⟨-, -, -, -, h5⟩ := upN_spec hd.lat hd.uni P.1 hP.ne hx
  obtain ⟨a, ha, r, hr, har⟩ := exists_inv_unif P.1 hq hq2
  obtain ⟨e, he, e', he', hee⟩ := exists_coprime hP.ne
  have heP : e ∉ P.1.asIdeal := by
    intro h'
    apply one_notMem P.1
    rw [← hee]
    exact Ideal.add_mem _ h' he'
  have h1 : e • (a • x) ∈ upA P.1.asIdeal d.N x' := by
    apply h4
    rw [← hN]
    exact h5 (Submodule.smul_mem_smul he ((le_sup_right : _ ≤ upA P.1.asIdeal d.N x)
      (Submodule.subset_span ⟨a, ha, rfl⟩)))
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 h1
  obtain ⟨b, hb, rfl⟩ := neighbourConstruct_mem_span.1 hv
  obtain ⟨β, hβ⟩ := neighbourConstruct_mem_inv.1 hb q hq
  have e1 : q • (e • (a • x)) = (e * r) • x := by
    rw [smul_comm q e, ← algebraMap_smul E q (a • x), smul_smul, har, algebraMap_smul, mul_smul]
  have e2 : q • (b • x') = β • x' := by
    rw [← algebraMap_smul E q (b • x'), smul_smul, ← hβ, algebraMap_smul]
  have e3 : (e * r) • x = q • u + β • x' := by
    rw [← e1, ← huv, smul_add, e2]
  have e4 : Ideal.Quotient.mk P.1.asIdeal (e * r) = Ideal.Quotient.mk P.1.asIdeal β := by
    have := congrArg (d.f P) e3
    rwa [hd.f_smul P _ x (le_locP _ _ hx), hfx, mul_one,
      hd.f_add P _ (le_locP _ _ (d.N.smul_mem q hu)) _ (le_locP _ _ (d.N.smul_mem β hx')),
      hd.f_smul P q u (le_locP _ _ hu), hd.f_smul P β x' (le_locP _ _ hx'), hfx',
      Ideal.Quotient.eq_zero_iff_mem.2 hq, zero_mul, zero_add, mul_one] at this
  have e5 : β - e * r ∈ P.1.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, e4, sub_self]
  refine mem_smul_of_loc (Submodule.sub_mem _ hx hx') (s := e * r)
    (fun hm => (P.1.isPrime.mem_or_mem hm).elim heP hr) ?_
  have e6 : (e * r) • (x - x') = q • u + (β - e * r) • x' := by
    rw [smul_sub, e3, sub_smul]
    abel
  rw [e6]
  exact Submodule.add_mem _ (Submodule.smul_mem_smul hq hu) (Submodule.smul_mem_smul e5 hx')
end Deco.Ok
end Formalism.L2.Col
