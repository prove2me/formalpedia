-- Prove2me | Definitions.hex_92.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_EopUEq
-- name    : Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_EopUEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T03:46:25.820594+00:00
-- url     : https://prove2.me/theorems/92d208ea-0476-542e-b3ba-f04ae1a30e6b
-- title:
--   Eop UEq
-- statement:
--   Definitions and structural lemmas for Eop UEq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedTrace/EopUEq.lean

import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_NatTr0Sum
import Theorems.hex_d6.hex_e7.Thm_Formalism_L2_Forms_Forms0_dn
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
section Pairs
variable (D : D7) (u : D.what₂.Word)
abbrev PD (v : (D.mem u).A.vT) (c : (D.mem u).C.cls 0) : Type :=
  Σ g : {g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) // g ((D.fm u).te 0 v c) = 1},
    {x : (D.fm u).lv 0 v ((D.fm u).dn 0 v c g.1) // (D.fm u).fv 0 v ((D.fm u).dn 0 v c g.1) x = 1}
abbrev PE (v : (D.mem u).A.vT) (c : (D.mem u).C.cls 0) : Type :=
  Σ g : {g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) // g ≠ 0},
    {x : (D.fm u).lv 0 v ((D.fm u).dn 0 v c g.1) // (D.fm u).fv 0 v ((D.fm u).dn 0 v c g.1) x = 1}
end Pairs
variable {D : D7} {u : D.what₂.Word}
def DnMvs (T : Forms0 D u) (v : (D.mem u).A.vT) (c : (D.mem u).C.cls 0)
    (γ : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) → UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)))
    (η : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) →
      UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (κ : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) → T.cls0.lev.U) : Prop :=
  ∀ g, g ≠ 0 → (∀ v', v' ≠ (T.atT.eV v).1 → bc (prV (E := D.host.E) v') (η g).1 = 1) ∧
    bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) (γ g).1 *
      (T.cls0.y ((D.fm u).dn 0 v c g)).1 = (T.cls0.y c).1 * (η g).1 * (κ g).1 ∧
    ∀ h, (D.fm u).dnT 0 v c g h = natTr0 T (γ g) (κ g) h
def DUFib0F (T : Forms0 D u) : Prop :=
  ∀ (v : (D.mem u).A.vT) (c : (D.mem u).C.cls 0),
  ∃ (γ : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) → UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)))
    (η : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) →
      UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (κ : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c) → T.cls0.lev.U)
    (Mu : ∀ g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk 0 v c),
      {x : (D.fm u).lv 0 v ((D.fm u).dn 0 v c g) // (D.fm u).fv 0 v ((D.fm u).dn 0 v c g) x = 1} →
        UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)),
    DnMvs T v c γ η κ ∧ (∀ g x, IsUpMvF T v ((D.fm u).dn 0 v c g) x.1 (Mu g x)) ∧
    ∃ (πD : PD D u v c → (D.fm u).lk 0 v c) (πE : PE D u v c → (D.fm u).lk 0 v c)
      (τ : ((D.mem u).A.Fv v)ˣ ≃ ((D.mem u).A.Fv v)ˣ),
      (∀ x, (Finset.univ.filter (fun q => πE q = x)).card =
        if x = 0 then 0 else (D.mem u).A.T ^ (D.R.N 0 - 1)) ∧
      (∀ x, (Finset.univ.filter (fun p => πD p = x)).card =
        if x = (D.fm u).te 0 v c then (D.mem u).A.T ^ (D.R.N 0 - 1)
        else if x ∈ Submodule.span ((D.mem u).A.Fv v) {(D.fm u).te 0 v c} then 0
        else (D.mem u).A.T ^ (D.R.N 0 - 2)) ∧
      ∀ G ∈ AdFun T.cls0.lev (embT D),
        (∀ p, πD p = (D.fm u).te 0 v c →
          G (T.cls0.y c * hcomp T (η p.1.1) (κ p.1.1) (Mu p.1.1 p.2)) = G (T.cls0.y c)) ∧
        (∀ p q, πD p = πE q → G (T.cls0.y c * hcomp T (η p.1.1) (κ p.1.1) (Mu p.1.1 p.2)) =
          G (T.cls0.y c * hcomp T (η q.1.1) (κ q.1.1) (Mu q.1.1 q.2))) ∧
        (∀ p q, πE p = πE q → G (T.cls0.y c * hcomp T (η p.1.1) (κ p.1.1) (Mu p.1.1 p.2)) =
          G (T.cls0.y c * hcomp T (η q.1.1) (κ q.1.1) (Mu q.1.1 q.2))) ∧
        (∀ (a : ((D.mem u).A.Fv v)ˣ) q, πE q = (a : (D.mem u).A.Fv v) • (D.fm u).te 0 v c →
          ∀ (k : ℤ), (k : (D.mem u).A.Fv v) = ((τ a : ((D.mem u).A.Fv v)ˣ) : (D.mem u).A.Fv v) →
          ∀ δ, IsDia T.cls0.lev (T.atT.eV v).1 (T.atT.eV v).2 k δ →
          G (T.cls0.y c * hcomp T (η q.1.1) (κ q.1.1) (Mu q.1.1 q.2)) = G (T.cls0.y c * δ))
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
end


