-- Prove2me | Definitions.hex_6e.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RestGramW
-- name    : Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RestGramW
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T20:54:13.29918+00:00
-- url     : https://prove2.me/theorems/6e098c35-7f14-58da-8d32-fa043ccacf9f
-- title:
--   Rest Gram W
-- statement:
--   Definitions and structural lemmas for Rest Gram W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/RestGramW.lean

import Definitions.hex_c1.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_IntSpanGSmul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.G.RelativeIndexFlags
open Formalism.L2.G.Cmp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}
def RestLatW (T : ∀ u : D.what₂.Word, Forms0 D u) (I : CmpIn D X) : Prop :=
  ∀ u w hg (i : (D.gat u w hg).comp) (L : (D.gat u w hg).P.Tup) (c : (D.mem u).C.cls 0)
    (g : ∀ v, GL (Fin ((D.gat u w hg).P.m + 1)) ((D.gat u w hg).P.Qq v)) (γ : GL (Fin (D.R.N 0)) D.host.E)
    (κ : ((T u).cls0).lev.U),
    (∀ v, L v = colSpan ((D.gat u w hg).P.W v) (g v : Matrix (Fin ((D.gat u w hg).P.m + 1)) (Fin ((D.gat u w hg).P.m + 1)) ((D.gat u w hg).P.Qq v))) →
    γ ∈ UJ (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)) →
    (locAt X u w hg I.B).IsPt i g (bc (inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) γ *
      (((T u).cls0).y c).1 * κ.1) →
    ∀ B' : GL (Fin (D.R.N 0)) D.host.E, Formalism.L2.Forms.IsLocBasis (D.what₂.places.resChar w)
      (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)) (clsCrd D u 0 (Nat.zero_le _) c)) B' →
    ∀ v, L v = colSpan ((D.gat u w hg).P.W v)
      (((castGL (locAt X u w hg I.B).rk ((D.gat u w hg).P.Qq v)).symm
        (bc ((locAt X u w hg I.B).iw v) ((locAt X u w hg I.B).B⁻¹ * γ * B')) :
          GL (Fin ((D.gat u w hg).P.m + 1)) ((D.gat u w hg).P.Qq v)) :
        Matrix (Fin ((D.gat u w hg).P.m + 1)) (Fin ((D.gat u w hg).P.m + 1)) ((D.gat u w hg).P.Qq v))
def RestGramW (I : CmpIn D X) : Prop :=
  ∀ u w hg (c : (D.mem u).C.cls 0) (B' : GL (Fin (D.R.N 0)) D.host.E), Formalism.L2.Forms.IsLocBasis (D.what₂.places.resChar w)
      (dualSet (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)) (clsCrd D u 0 (Nat.zero_le _) c)) B' →
    ∀ v a b,
      (locAt X u w hg I.B).iw v ((cT (sigD D : D.host.E →+* D.host.E) B'.1 * gramN D 0 (Nat.zero_le _) * B'.1) a b) ∈
        Set.range (algebraMap ((D.gat u w hg).P.W v) ((D.gat u w hg).P.Qq v)) ∧
      (locAt X u w hg I.B).iw v ((cT (sigD D : D.host.E →+* D.host.E) B'.1 * gramN D 0 (Nat.zero_le _) * B'.1)⁻¹ a b) ∈
        Set.range (algebraMap ((D.gat u w hg).P.W v) ((D.gat u w hg).P.Qq v))
end Formalism.L2.G.RelativeIndexFlags


