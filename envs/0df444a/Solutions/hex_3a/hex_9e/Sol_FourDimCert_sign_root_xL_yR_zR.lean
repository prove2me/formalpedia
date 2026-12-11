-- Prove2me | solution 1 for FourDimCert.sign_root_xL_yR_zR
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:45:19.179963+00:00
-- url     : https://prove2.me/submissions/1b51f782-d6c1-4c03-b000-16715c090f6d

import Definitions.hex_b9.hex_27.Def_KissingNumberFourCertificate
import Theorems.hex_b4.hex_55.Thm_FourDimCert_sign_root_xL_yR_zR_xL
import Theorems.hex_9d.hex_b7.Thm_FourDimCert_sign_root_xL_yR_zR_xR

set_option autoImplicit false
set_option maxRecDepth 8192

open Bernstein FourDimCert

private theorem check_split (d g : Degrees) (b : Box) (poly gram : IntTensor)
    (axis : Axis) (left right : SignTree)
    (hl : checkTree d g (b.half axis false) (bisectCoefficients d poly axis false)
      (bisectCoefficients g gram axis false) left = true)
    (hr : checkTree d g (b.half axis true) (bisectCoefficients d poly axis true)
      (bisectCoefficients g gram axis true) right = true) :
    checkTree d g b poly gram (.split axis left right) = true := by
  simp [checkTree, hl, hr]

theorem solution : Bernstein.checkTree FourDimCert.rootPolyDegree FourDimCert.rootGramDegree
    (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half FourDimCert.rootBox .x false) .y true) .z true)
    (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree FourDimCert.rootPoly .x false) .y true) .z true)
    (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree FourDimCert.rootGram .x false) .y true) .z true)
    (.split .x
      (.split .y
        (.split .z
          (.split .y
            (.split .z
              (.polynomial)
              (.polynomial))
            (.polynomial))
          (.polynomial))
        (.split .z
          (.polynomial)
          (.split .y
            (.polynomial)
            (.split .z
              (.polynomial)
              (.split .x
                (.outsideGram)
                (.split .y
                  (.polynomial)
                  (.split .z
                    (.polynomial)
                    (.split .x
                      (.outsideGram)
                      (.split .x
                        (.outsideGram)
                        (.split .y
                          (.polynomial)
                          (.split .z
                            (.polynomial)
                            (.outsideGram))))))))))))
      (.split .x
        (.split .y
          (.split .z
            (.polynomial)
            (.polynomial))
          (.split .z
            (.polynomial)
            (.split .y
              (.polynomial)
              (.split .z
                (.polynomial)
                (.split .x
                  (.split .y
                    (.polynomial)
                    (.split .z
                      (.polynomial)
                      (.split .y
                        (.polynomial)
                        (.split .z
                          (.polynomial)
                          (.split .y
                            (.polynomial)
                            (.split .x
                              (.outsideGram)
                              (.split .x
                                (.split .z
                                  (.polynomial)
                                  (.outsideGram))
                                (.polynomial))))))))
                  (.polynomial))))))
        (.polynomial))) = true := by
  apply check_split
  · exact FourDimCert.sign_root_xL_yR_zR_xL
  · exact FourDimCert.sign_root_xL_yR_zR_xR

#print axioms solution
