-- Prove2me | Definitions.hex_1c.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreExtra
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreExtra
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:39:50.097417+00:00
-- url     : https://prove2.me/theorems/1c871d8b-d828-4686-96c3-7bf7e62712da
-- title:
--   Imports More Extra
-- statement:
--   Definitions and structural lemmas for Imports More Extra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsMoreExtra.lean

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
theorem UpperTheory.Reformulated.B.Qh15.aux1 :
    ∀ {A : Type} [inst : CommRing A],
      @SMulCommClass A A A
        (@Algebra.toSMul A A (@CommRing.toCommSemiring A inst)
          (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst)) (@Algebra.id A (@CommRing.toCommSemiring A inst)))
        (@instSMulOfMul A
          (@Distrib.toMul A (@instDistribOfSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst))))) := by
  intro A _
  infer_instance
theorem UpperTheory.Reformulated.B.Qh15.aux2 :
    ∀ {G A : Type} [inst : Group G] [inst_1 : CommRing A]
      (κ :
        @MonoidHom G (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
          (@MulOneClass.toMulOne G (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
          (@MulOneClass.toMulOne
            (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            (@Units.instMulOneClass A
              (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))))),
      @Eq
        (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
          (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
          (@RingHom.id A (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
          A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
          (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
          (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
          (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
        (@HSMul.hSMul A
          (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@RingHom.id A
              (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
          (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@RingHom.id A
              (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
          (@instHSMul A
            (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@RingHom.id A
                (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            (@LinearMap.instSMul A A A A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@RingHom.id A
                (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              (@NonUnitalNonAssocSemiring.toDistribSMul A
                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring A
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing A
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing A (@CommRing.toNonUnitalCommRing A inst_1)))))
              (@UpperTheory.Reformulated.B.Qh15.aux1 A inst_1)))
          (@Units.val A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@DFunLike.coe
              (@MonoidHom G
                (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                (@MulOneClass.toMulOne G
                  (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
                (@MulOneClass.toMulOne
                  (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                  (@Units.instMulOneClass A
                    (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))))
              G
              (fun (x : G) ↦
                @Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              (@MonoidHom.instFunLike G
                (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                (@MulOneClass.toMulOne G
                  (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
                (@MulOneClass.toMulOne
                  (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                  (@Units.instMulOneClass A
                    (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))))
              κ
              (@OfNat.ofNat G (nat_lit 1)
                (@One.toOfNat1 G
                  (@MulOne.toOne G
                    (@MulOneClass.toMulOne G
                      (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst)))))))))
          (@LinearMap.id A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))))
        (@OfNat.ofNat
          (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@RingHom.id A
              (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
          (nat_lit 1)
          (@One.toOfNat1
            (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@RingHom.id A
                (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            (@MulOne.toOne
              (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@RingHom.id A
                  (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              (@MulOneClass.toMulOne
                (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                  (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                  (@RingHom.id A
                    (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                  A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                  (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                  (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                  (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                (@MulZeroOneClass.toMulOneClass
                  (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                    (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                    (@RingHom.id A
                      (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                    A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                    (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                    (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                    (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                  (@instMulZeroOneClassOfSemiring
                    (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                      (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                      (@RingHom.id A
                        (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                      A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                      (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                      (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                      (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                    (@Module.End.instSemiring A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                      (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                      (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))))))))) := by
  intro G A _ _ κ
  ext
  simp
theorem UpperTheory.Reformulated.B.Qh15.aux3 :
    ∀ {G A : Type} [inst : Group G] [inst_1 : CommRing A]
      (κ :
        @MonoidHom G (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
          (@MulOneClass.toMulOne G (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
          (@MulOneClass.toMulOne
            (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            (@Units.instMulOneClass A
              (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))))
      (g h : G),
      @Eq
        (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
          (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
          (@RingHom.id A (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
          A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
          (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
          (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
          (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
        (@HSMul.hSMul A
          (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@RingHom.id A
              (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
          (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@RingHom.id A
              (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
          (@instHSMul A
            (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@RingHom.id A
                (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            (@LinearMap.instSMul A A A A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@RingHom.id A
                (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              (@NonUnitalNonAssocSemiring.toDistribSMul A
                (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring A
                  (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing A
                    (@NonUnitalCommRing.toNonUnitalNonAssocCommRing A (@CommRing.toNonUnitalCommRing A inst_1)))))
              (@UpperTheory.Reformulated.B.Qh15.aux1 A inst_1)))
          (@Units.val A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@DFunLike.coe
              (@MonoidHom G
                (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                (@MulOneClass.toMulOne G
                  (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
                (@MulOneClass.toMulOne
                  (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                  (@Units.instMulOneClass A
                    (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))))
              G
              (fun (x : G) ↦
                @Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              (@MonoidHom.instFunLike G
                (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                (@MulOneClass.toMulOne G
                  (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
                (@MulOneClass.toMulOne
                  (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                  (@Units.instMulOneClass A
                    (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))))
              κ
              (@HMul.hMul G G G
                (@instHMul G
                  (@MulOne.toMul G
                    (@MulOneClass.toMulOne G
                      (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))))
                g h)))
          (@LinearMap.id A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))))
        (@HMul.hMul
          (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@RingHom.id A
              (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
          (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@RingHom.id A
              (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
          (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@RingHom.id A
              (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
          (@instHMul
            (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@RingHom.id A
                (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            (@MulOne.toMul
              (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@RingHom.id A
                  (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              (@MulOneClass.toMulOne
                (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                  (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                  (@RingHom.id A
                    (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                  A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                  (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                  (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                  (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                (@MulZeroOneClass.toMulOneClass
                  (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                    (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                    (@RingHom.id A
                      (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                    A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                    (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                    (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                    (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                  (@instMulZeroOneClassOfSemiring
                    (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                      (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                      (@RingHom.id A
                        (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                      A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                      (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                      (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                      (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                    (@Module.End.instSemiring A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                      (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                      (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))))))))
          (@HSMul.hSMul A
            (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@RingHom.id A
                (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@RingHom.id A
                (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            (@instHSMul A
              (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@RingHom.id A
                  (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              (@LinearMap.instSMul A A A A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@RingHom.id A
                  (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                (@NonUnitalNonAssocSemiring.toDistribSMul A
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring A
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing A
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing A (@CommRing.toNonUnitalCommRing A inst_1)))))
                (@UpperTheory.Reformulated.B.Qh15.aux1 A inst_1)))
            (@Units.val A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@DFunLike.coe
                (@MonoidHom G
                  (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                  (@MulOneClass.toMulOne G
                    (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
                  (@MulOneClass.toMulOne
                    (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                    (@Units.instMulOneClass A
                      (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))))
                G
                (fun (x : G) ↦
                  @Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                (@MonoidHom.instFunLike G
                  (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                  (@MulOneClass.toMulOne G
                    (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
                  (@MulOneClass.toMulOne
                    (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                    (@Units.instMulOneClass A
                      (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))))
                κ g))
            (@LinearMap.id A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))))
          (@HSMul.hSMul A
            (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@RingHom.id A
                (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@RingHom.id A
                (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            (@instHSMul A
              (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@RingHom.id A
                  (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              (@LinearMap.instSMul A A A A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@RingHom.id A
                  (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                (@NonUnitalNonAssocSemiring.toDistribSMul A
                  (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring A
                    (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing A
                      (@NonUnitalCommRing.toNonUnitalNonAssocCommRing A (@CommRing.toNonUnitalCommRing A inst_1)))))
                (@UpperTheory.Reformulated.B.Qh15.aux1 A inst_1)))
            (@Units.val A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@DFunLike.coe
                (@MonoidHom G
                  (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                  (@MulOneClass.toMulOne G
                    (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
                  (@MulOneClass.toMulOne
                    (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                    (@Units.instMulOneClass A
                      (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))))
                G
                (fun (x : G) ↦
                  @Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                (@MonoidHom.instFunLike G
                  (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                  (@MulOneClass.toMulOne G
                    (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
                  (@MulOneClass.toMulOne
                    (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                    (@Units.instMulOneClass A
                      (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))))
                κ h))
            (@LinearMap.id A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))))) := by
  intro G A _ _ κ g h
  ext
  simp [mul_comm]
noncomputable def UpperTheory.Reformulated.B.Qh15.chRep :
    {G A : Type} →
      [inst : Group G] →
        [inst_1 : CommRing A] →
          @MonoidHom G (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              (@MulOneClass.toMulOne G (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
              (@MulOneClass.toMulOne
                (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                (@Units.instMulOneClass A
                  (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))) →
            @Representation A G A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))
              (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))) :=
    fun {G A : Type} [inst : Group G] [inst_1 : CommRing A]
        (κ :
          @MonoidHom G (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            (@MulOneClass.toMulOne G (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
            (@MulOneClass.toMulOne
              (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              (@Units.instMulOneClass A
                (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))))) ↦
      @MonoidHom.mk G
        (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
          (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
          (@RingHom.id A (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
          A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
          (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
          (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
          (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
        (@MulOneClass.toMulOne G (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
        (@MulOneClass.toMulOne
          (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@RingHom.id A
              (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
          (@MulZeroOneClass.toMulOneClass
            (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@RingHom.id A
                (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            (@instMulZeroOneClassOfSemiring
              (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@RingHom.id A
                  (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              (@Module.End.instSemiring A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))))))
        (@OneHom.mk G
          (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
            (@RingHom.id A
              (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
            (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
          (@MulOne.toOne G
            (@MulOneClass.toMulOne G (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst)))))
          (@MulOne.toOne
            (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
              (@RingHom.id A
                (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
              (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
            (@MulOneClass.toMulOne
              (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@RingHom.id A
                  (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              (@MulZeroOneClass.toMulOneClass
                (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                  (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                  (@RingHom.id A
                    (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                  A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                  (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                  (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                  (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                (@instMulZeroOneClassOfSemiring
                  (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                    (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                    (@RingHom.id A
                      (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                    A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                    (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                    (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                    (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                  (@Module.End.instSemiring A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                    (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                    (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))))))
          (fun (g : G) ↦
            @HSMul.hSMul A
              (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@RingHom.id A
                  (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@RingHom.id A
                  (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
              (@instHSMul A
                (@LinearMap A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                  (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                  (@RingHom.id A
                    (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                  A A (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                  (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                  (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                  (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                (@LinearMap.instSMul A A A A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                  (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                  (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                  (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                  (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                  (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                  (@RingHom.id A
                    (@Semiring.toNonAssocSemiring A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                  (@NonUnitalNonAssocSemiring.toDistribSMul A
                    (@NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring A
                      (@NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing A
                        (@NonUnitalCommRing.toNonUnitalNonAssocCommRing A (@CommRing.toNonUnitalCommRing A inst_1)))))
                  (@UpperTheory.Reformulated.B.Qh15.aux1 A inst_1)))
              (@Units.val A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@DFunLike.coe
                  (@MonoidHom G
                    (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                    (@MulOneClass.toMulOne G
                      (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
                    (@MulOneClass.toMulOne
                      (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                      (@Units.instMulOneClass A
                        (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))))
                  G
                  (fun (x : G) ↦
                    @Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                  (@MonoidHom.instFunLike G
                    (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                    (@MulOneClass.toMulOne G
                      (@Monoid.toMulOneClass G (@DivInvMonoid.toMonoid G (@Group.toDivInvMonoid G inst))))
                    (@MulOneClass.toMulOne
                      (@Units A (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))
                      (@Units.instMulOneClass A
                        (@Semiring.toMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))))))
                  κ g))
              (@LinearMap.id A A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1))
                (@Semiring.toAddCommMonoid A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))
                (@Semiring.toModule A (@CommSemiring.toSemiring A (@CommRing.toCommSemiring A inst_1)))))
          (@UpperTheory.Reformulated.B.Qh15.aux2 G A inst inst_1 κ))
        (@UpperTheory.Reformulated.B.Qh15.aux3 G A inst inst_1 κ)


